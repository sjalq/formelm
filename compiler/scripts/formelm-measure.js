"use strict";

// Opt-in observations only. Neither the compiler nor the independent
// checker reads a measurement when deciding whether a proof holds.
const assert = require("node:assert/strict");
const fs = require("node:fs");
const os = require("node:os");
const path = require("node:path");
const { fileURLToPath } = require("node:url");
const { spawnSync } = require("node:child_process");

function resources() {
  const { maxRSS, userCPUTime, systemCPUTime } = process.resourceUsage();
  return { pid: process.pid, platform: process.platform, node: process.version,
    peakBytes: maxRSS * 1024, method: "process.resourceUsage().maxRSS (KiB)",
    userMs: userCPUTime / 1000, systemMs: systemCPUTime / 1000 };
}

// Loaded via node --require only in a measured child. A missing receipt
// (e.g. the process was killed) is an error, never a zero memory value.
if (process.env.FORMELM_CHILD_STATS) {
  const file = process.env.FORMELM_CHILD_STATS;
  delete process.env.FORMELM_CHILD_STATS;
  process.on("exit", () => fs.writeFileSync(file, JSON.stringify(resources()), { flag: "wx" }));
}

function bytes(value) {
  return Buffer.byteLength(JSON.stringify(value));
}

function save(file, report) {
  fs.mkdirSync(path.dirname(file), { recursive: true });
  const temporary = file + "." + process.pid + ".tmp";
  fs.writeFileSync(temporary, JSON.stringify(report, null, 2) + "\n", { flag: "wx" });
  fs.renameSync(temporary, file);
}

function options(args) {
  const flags = args.filter(arg => /^--measure(-dir)?=/.test(arg));
  const work = args.includes("--count-work");
  const rest = args.filter(arg => !flags.includes(arg) && arg !== "--count-work");
  if (!flags.length && !work) return { args: rest };
  assert.equal(flags.length, 1, "Supply one --measure=<output.json> for measurements");
  const [flag] = flags;
  const target = flag.slice(flag.indexOf("=") + 1);
  assert.ok(target.length, "A measurement output path is required");
  const staged = flag.startsWith("--measure-dir=");
  const file = staged
    ? path.join(target, path.basename(rest[0] || "guida.js") + ".json") : target;
  // CMake can rebuild a stage. Only replace a previous receipt written
  // in that mode. An explicit one-off filename must always be fresh.
  if (fs.existsSync(file)) {
    const stat = fs.lstatSync(file);
    const message = "Refusing to overwrite " + file;
    assert.ok(staged && stat.isFile() && !rest.some(arg => path.resolve(arg) === path.resolve(file)), message);
    const previous = JSON.parse(fs.readFileSync(file, "utf8"));
    assert.ok(previous.format === "formelm-metrics-v1" && previous.kind === "gate", message);
  }
  return { args: rest, file: path.resolve(file), work };
}

function record(kind, settings, run) {
  if (!settings.file) return run();
  const start = performance.now();
  const metrics = { format: "formelm-metrics-v1", kind, mode: settings.work ? "coverage" : "timing",
    started: new Date().toISOString(), verification: [], replays: [] };
  try {
    const result = run(metrics);
    metrics.ok = true;
    return result;
  } catch (error) {
    metrics.ok = false;
    metrics.reason = error.message;
    throw error;
  } finally {
    metrics.wallMs = performance.now() - start;
    metrics.process = resources();
    save(settings.file, metrics);
  }
}

// A V8 block with the same count as its parent can omit its own range.
// Read the most specific range that contains the operation.
function countWork(source, functions) {
  const ranges = functions.flatMap(fn => fn.ranges);
  function visits(offset) {
    let inner;
    for (const range of ranges) {
      if (range.startOffset <= offset && offset < range.endOffset &&
          (!inner || range.endOffset - range.startOffset < inner.endOffset - inner.startOffset)) {
        inner = range;
      }
    }
    assert.ok(inner && inner.startOffset > 0, "Uncovered compiler counter at " + offset);
    return inner.count;
  }
  const blocks = [...source.matchAll(/^var \$\w+\$\w+\$([\w$]+) = /gm)];
  const definitions = new Map();
  blocks.forEach((match, i) => {
    const name = match[1];
    if (!name.startsWith("FormElm$")) return;
    const start = match.index;
    const end = blocks[i + 1]?.index ?? source.length;
    definitions.set(name.slice(8), { start, body: source.slice(start, end) });
  });
  function count(name, pattern, expected) {
    const block = definitions.get(name);
    assert.ok(block, "Missing compiler counter in " + name);
    const sites = [...block.body.matchAll(pattern)];
    assert.equal(sites.length, expected, "Review the counter sites in " + name);
    return sites.reduce((sum, site) => sum + visits(block.start + site.index), 0);
  }

  const runs = count("Search$runWith", /return search\(steps\);/g, 1);
  const goals = count("Auto$solve", /function \(context, path, ctx, goal\)/g, 1);
  const misses = count("Search$choose", /continue loop;/g, 2);
  const steps = count("Search$step", /\bsteps - 1\b/g, 1);
  const worklist = count("Search$explore", /\bsteps - 1\b/g, 2);
  const reductionByFunction = {};
  let fuelSites = 0;
  for (const [name, { start, body }] of definitions) {
    if (!name.startsWith("Kernel$")) continue;
    // Some stand-alone helpers use Term.addIndex for a total decrement.
    // Count only its fuel arguments, never the adjustments to binder indices.
    const sites = [
      ...body.matchAll(/\b(?:fuel|budget|remaining|f\d*) - 1\b/g),
      ...body.matchAll(/\$Kernel\$Term\$addIndex, (?:fuel|available), -1\b/g),
    ];
    if (sites.length) {
      reductionByFunction[name] = sites.reduce((sum, site) => sum + visits(start + site.index), 0);
      fuelSites += sites.length;
    }
  }
  assert.ok(Object.hasOwn(reductionByFunction, "Kernel$evalWithFuel") ||
    Object.hasOwn(reductionByFunction, "Kernel$Evaluation$step") ||
    Object.hasOwn(reductionByFunction, "Kernel$Evaluation$dispatch"), "Missing kernel fuel counters");
  return {
    searchRuns: runs, goalsVisited: goals, failedAlternatives: misses, searchSteps: steps + worklist,
    worklistSteps: worklist, fuelSites,
    reductionFuel: Object.values(reductionByFunction).reduce((a, b) => a + b, 0),
    reductionByFunction,
  };
}

// Counters are observed on the same unmodified compiler file used to
// verify. Keep this separate from timing, since coverage slows V8 down.
function coverage(directory) {
  const scripts = fs.readdirSync(directory).flatMap(file =>
    JSON.parse(fs.readFileSync(path.join(directory, file), "utf8")).result);
  for (const { url, functions } of scripts) {
    if (!url.startsWith("file:")) continue;
    const file = fileURLToPath(url);
    if (!fs.existsSync(file)) continue;
    const source = fs.readFileSync(file, "utf8");
    if (/^var \$\w+\$\w+\$FormElm\$Auto\$solve = /m.test(source)) return countWork(source, functions);
  }
  throw new Error("No FormElm compiler in the V8 coverage report");
}

function measuredNode(args, settings, sample, work = false) {
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), "formelm-measure-"));
  const stats = path.join(dir, "process.json");
  const traces = path.join(dir, "v8");
  try {
    const env = { ...(settings.env || process.env), FORMELM_CHILD_STATS: stats };
    if (work) env.NODE_V8_COVERAGE = traces;
    const start = performance.now();
    const result = spawnSync(process.execPath, ["--require", __filename, ...args], { ...settings, env });
    sample.wallMs = performance.now() - start;
    sample.status = result.status;
    sample.signal = result.signal;
    if (result.error) throw result.error;
    if (result.signal) throw new Error("Compiler terminated by " + result.signal);
    sample.process = JSON.parse(fs.readFileSync(stats, "utf8"));
    if (work) sample.work = coverage(traces);
    return result;
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
}

module.exports = { bytes, measuredNode, options, record, resources, save, countWork, coverage };
