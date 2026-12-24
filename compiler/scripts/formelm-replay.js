#!/usr/bin/env node
"use strict";

// A second implementation of the axiom-free fragment of FormElm Core.
// It uses fresh symbols, capture-free substitution and direct reduction.
// It knows nothing about Elm syntax, tactics or the compiler's evaluator.
const assert = require("node:assert/strict");
const fs = require("node:fs");

const PROP = "Prop";
const MANY = "many";
const EMPTY = new Map();

function requireThat(ok, message) {
  if (!ok) throw new Error(message);
}

function tuple(value, size) {
  requireThat(Array.isArray(value) && value.length === size, "Malformed node, expected " + size + " items");
  return value;
}

function list(xs) {
  requireThat(Array.isArray(xs), "Expected a list");
  return xs;
}

function quantity(q) {
  requireThat(q === 0 || q === 1 || q === MANY, "Invalid binder quantity");
  return q;
}

// Closed levels stay numeric. For an open one, entry zero is the
// constant and entry i+1 is the offset on parameter i. A missing
// variable is below every possible offset.
function vector(u) {
  if (typeof u === "number") {
    requireThat(Number.isInteger(u) && u >= 0 && u < 1000000, "Invalid universe");
    return [u];
  }
  requireThat(typeof u === "string" && u.includes("."), "Invalid universe");
  const fields = u.split(".").map(n => {
    if (n === "_") return -1;
    requireThat(/^(0|[1-9]\d{0,5})$/.test(n), "Invalid universe offset");
    return Number(n);
  });
  requireThat(fields[0] >= 0 && fields.at(-1) >= 0 && fields.every(n => n <= fields[0]),
    "Non-canonical universe");
  return fields;
}

function canonical(fields) {
  while (fields.at(-1) === -1) fields.pop();
  requireThat(fields[0] >= 0 && fields[0] < 1000000, "Invalid universe");
  return fields.length === 1 ? fields[0] : fields.map(n => n === -1 ? "_" : n).join(".");
}

function level(u) {
  if (u !== PROP) vector(u);
  return u;
}

function raise(u, amount = 1) {
  if (u === PROP) return 0;
  return canonical(vector(u).map(n => n < 0 ? n : n + amount));
}

function imax(a, b) {
  if (a === PROP || b === PROP) return b;
  const x = vector(a), y = vector(b);
  return canonical(Array.from({ length: Math.max(x.length, y.length) },
    (_, i) => Math.max(x[i] ?? -1, y[i] ?? -1)));
}

function instantiateLevel(u, values) {
  if (u === PROP || typeof u === "number") return u;
  const [floor, ...offsets] = vector(u);
  return offsets.reduce((result, n, i) => n < 0 ? result : imax(result, raise(values[i], n)), floor);
}

function parseLevels(digits, allowProp) {
  return digits.split(",").map(token => {
    if (allowProp && token === "-1") return PROP;
    if (token.includes(".")) return level(token);
    requireThat(/^(0|[1-9]\d{0,5})$/.test(token), "Invalid universe instance " + token);
    return Number(token);
  });
}

function instanceName(member, levels, builtin) {
  if (levels.every(n => n === 0)) return member;
  const args = levels.map(n => n === PROP ? "-1" : n).join(",");
  return builtin ? "$u:" + member + ":" + args : "$p:" + args + ":" + member;
}

function splitInstance(name) {
  if (name.startsWith("$p:")) {
    const end = name.indexOf(":", 3);
    requireThat(end > 3 && end < name.length - 1, "Malformed polymorphic instance");
    return [name.slice(end + 1), parseLevels(name.slice(3, end), false), false];
  }
  if (name.startsWith("$u:")) {
    const [, member, digits, ...extra] = name.split(":");
    requireThat(digits && !extra.length, "Invalid universe instance " + name);
    return [member, parseLevels(digits, member === "Eq" || member === "Refl"), true];
  }
}

// Operate on the raw tree first. Decoding the result gives each instance
// fresh local binders, independently of the symbols in its template.
function specializeTerm(t, values) {
  const visit = x => specializeTerm(x, values);
  const at = u => instantiateLevel(u, values);
  if (typeof t === "string") {
    const instance = splitInstance(t);
    return instance ? instanceName(instance[0], instance[1].map(at), instance[2]) : t;
  }
  if (typeof t === "number") return t;
  switch (t[0]) {
    case "sort": return ["sort", at(t[1])];
    case "rec": return ["rec", visit(t[1]), at(t[2]), t[3].map(visit), visit(t[4]),
      t[5].map(visit), t[6].map(visit), visit(t[7])];
    default: return [t[0], ...t.slice(1).map(visit)];
  }
}

const sort = u => ["sort", level(u)];
const application = (fn, arg) => ["app", fn, arg];
const apply = (fn, args) => args.reduce(application, fn);
const pi = (args, result) => args.reduceRight((body, { q, type, id }) => ["pi", q, type, id, body], result);
const binder = (q, type) => ({ q: quantity(q), type, id: Symbol() });
const extend = (ctx, binding) => new Map(ctx).set(binding.id, binding);
const is = (term, tag) => Array.isArray(term) && term[0] === tag;

function spine(term) {
  const args = [];
  while (is(term, "app")) {
    args.push(term[2]);
    term = term[1];
  }
  return [term, args.reverse()];
}

// Every binding in a decoded declaration has its own symbol. Open binders
// are always instantiated with fresh variables before comparing their bodies.
// Single-variable instantiation dominates replay. Keep its symbol inline
// and use a map for simultaneous substitution. Replacements are already
// in the target scope, so never recurse into one after looking it up.
function rewrite(t, bindings, value) {
  if (typeof t === "symbol") {
    if (typeof bindings === "symbol") return t === bindings ? value : t;
    return bindings.get(t) ?? t;
  }
  if (!Array.isArray(t)) return t;
  switch (t[0]) {
    case "sort":
      return t;
    case "app": {
      const fn = rewrite(t[1], bindings, value);
      const arg = rewrite(t[2], bindings, value);
      return fn === t[1] && arg === t[2] ? t : application(fn, arg);
    }
    case "lam":
    case "pi":
    case "let": {
      const first = t[0] === "let" ? rewrite(t[1], bindings, value) : t[1];
      const second = rewrite(t[2], bindings, value);
      // Recursive hypotheses share the minors of their recursor. When a
      // binder reappears, it shadows just its own symbol and only in its body.
      let body = t[4];
      if (typeof bindings === "symbol") {
        if (bindings !== t[3]) body = rewrite(body, bindings, value);
      } else if (bindings.has(t[3])) {
        const under = new Map(bindings);
        under.delete(t[3]);
        if (under.size) body = rewrite(body, under);
      } else {
        body = rewrite(body, bindings);
      }
      return first === t[1] && second === t[2] && body === t[4]
        ? t : [t[0], first, second, t[3], body];
    }
    case "rec": {
      const params = replaceList(t[3], bindings, value);
      const motive = rewrite(t[4], bindings, value);
      const minors = replaceList(t[5], bindings, value);
      const indices = replaceList(t[6], bindings, value);
      const major = rewrite(t[7], bindings, value);
      return params === t[3] && motive === t[4] && minors === t[5] && indices === t[6] && major === t[7]
        ? t : ["rec", t[1], t[2], params, motive, minors, indices, major];
    }
    default:
      throw new Error("Unknown expression in substitution");
  }
}

function replaceList(items, bindings, value) {
  let out = items;
  for (let i = 0; i < items.length; i++) {
    const next = rewrite(items[i], bindings, value);
    if (next === items[i]) continue;
    if (out === items) out = items.slice();
    out[i] = next;
  }
  return out;
}

const substitute = (t, v, x) => rewrite(t, v, x);
const replace = (t, bindings) => bindings.size ? rewrite(t, bindings) : t;
const instantiate = (fn, arg) => substitute(fn[4], fn[3], arg);

function substitution(params, values) {
  requireThat(params.length === values.length, "Telescope arity mismatch");
  return new Map(params.map((p, i) => [p.id, values[i]]));
}

// Compare the syntax before unfolding any globals. Decoded local variables
// carry their actual binder symbols. Matching open expressions therefore
// need no reduction or context-independent cache.
function identical(a, b) {
  if (a === b) return true;
  return Array.isArray(a) && Array.isArray(b) && a.length === b.length &&
    a.every((x, i) => identical(x, b[i]));
}

function mentions(t, name) {
  return t === name || (Array.isArray(t) && t.some(x => mentions(x, name)));
}

// No linear variable can be evaluated twice in sequence. An unreachable
// branch can satisfy further obligations but cannot undo a use.
const none = { used: new Set(), impossible: false };

function sequence(left, right) {
  const used = new Set(left.used);
  for (const x of right.used) {
    requireThat(!used.has(x), "Linear argument used twice");
    used.add(x);
  }
  return { used, impossible: left.impossible || right.impossible };
}

function discharge(binding, usage) {
  if (binding.q !== 1) return usage;
  const used = new Set(usage.used);
  requireThat(used.delete(binding.id) || usage.impossible, "Unused linear argument");
  return { used, impossible: usage.impossible };
}

function leaveLambda(binding, body, applied) {
  const usage = discharge(binding, body);
  // A closure has returned even when invoking it would be impossible.
  return applied ? usage : { used: usage.used, impossible: false };
}

function alternatives(usages) {
  const live = usages.find(u => !u.impossible);
  const used = new Set(usages.flatMap(u => [...u.used]));
  for (const u of usages) {
    requireThat(u.impossible || u.used.size === used.size, "Linear usage differs across branches");
  }
  return { used, impossible: !live };
}

function unrestricted(u) {
  requireThat(u.used.size === 0, "An unrestricted computation captures a linear argument");
}

// Exactly these two proposition families may eliminate into a data type.
// Reusing a familiar name on a different family cannot grant this rule.
const largeElimination = new Map([
  ["Empty", ["ind", "Empty", [], [], PROP, []]],
  ["Eq", ["ind", "Eq", [[0, sort(0)], [0, 0]], [[0, 1]], PROP, [["Refl", [], [0]]]]],
]);

class Checker {
  constructor(prefix, nested, symbolic) {
    this.symbolic = symbolic;
    this.schemes = new Map();
    this.nested = nested;
    this.heads = new WeakMap();
    this.templates = new Map();
    this.equalities = new Set(["Eq"]);
    for (const decl of prefix) {
      if (decl[0] === "ind" && ["Eq", "List", "Maybe", "Result", "Pair", "Triple"].includes(decl[1])) {
        this.templates.set(decl[1], decl);
        for (const [name] of decl[5]) this.templates.set(name, decl);
      }
    }
    this.globals = new Map();
    this.families = new Map();
    this.owners = new Map();
  }

  fresh(name, derived = false) {
    requireThat(typeof name === "string" && name.length && !this.globals.has(name) &&
      (derived || (!name.startsWith("$u:") && !name.startsWith("$p:"))),
      "Invalid or duplicate global " + name);
  }

  recordLevel(u, cost = 1) {
    if (typeof u !== "string" || u === PROP) return u;
    requireThat(this.symbolic && this.parameters, "Unbound universe parameter");
    vector(u).slice(1).forEach((n, i) => {
      if (n >= 0) this.parameters.set(i, Math.max(this.parameters.get(i) ?? 0, n + cost));
    });
    return u;
  }

  // A signature is checked at arbitrary, independent parameters first.
  // Every used instance is then checked again after simultaneous substitution.
  instantiate(name, scheme, values) {
    const { signature, raw, proof, transparent, bounds } = scheme;
    requireThat(values.length === bounds.length &&
      values.every((u, i) => vector(u)[0] + bounds[i] < 1000000), "Invalid universe arguments for " + name);
    const outer = this.references, saved = this.parameters;
    this.references = new Set();
    this.parameters = new Map();
    try {
      const type = this.term(specializeTerm(signature, values), []);
      const u = this.sortOf(EMPTY, type);
      requireThat(!proof || u === PROP, "Instantiated theorem must state a proposition");
      const body = this.term(specializeTerm(raw, values), []);
      unrestricted(this.check(EMPTY, body, type, proof));
      this.globals.set(name, { type, body, transparent });
    } finally {
      this.references = outer;
      this.parameters = saved;
    }
  }

  // Reconstruct only the exact template the owner checked. A derived
  // family gets elimination rights only from the pinned prelude.
  ensure(name) {
    if (typeof name !== "string") return;
    const instance = splitInstance(name);
    if (!instance) return;
    const [member, levels, builtin] = instance;
    requireThat(instanceName(member, levels, builtin) === name, "Invalid universe instance " + name);
    if (!builtin) {
      const scheme = this.schemes.get(member);
      requireThat(this.symbolic && scheme && levels.length === scheme.bounds.length,
        "Unknown or malformed polymorphic instance " + name);
      levels.forEach((u, i) => this.recordLevel(u, scheme.bounds[i]));
      if (!this.globals.has(name)) {
        this.instantiate(name, scheme, levels);
        this.owners.set(name, member);
      }
      return;
    }
    levels.forEach(u => this.recordLevel(u));
    if (this.globals.has(name)) return;
    const template = this.templates.get(member);
    requireThat(template, "Invalid universe instance " + name);
    const [, base, params, indices, result, ctors] = template;
    requireThat(levels.length === (base === "Eq" ? 1 : params.length), "Invalid universe instance " + name);
    const key = id => instanceName(id, levels, true);
    const family = key(base);
    const rename = t => Array.isArray(t) ? t.map(rename) : t === base ? family : t;
    const binders = params.map(([q, type], i) => [q, i < levels.length ? sort(levels[i]) : type]);
    const constructors = ctors.map(([id, fields, args]) => [key(id), rename(fields), rename(args)]);
    this.fresh(family, true);
    this.owners.set(family, base);
    this.inductive(["ind", family, binders, indices, result === PROP ? PROP : levels.reduce(imax, 0), constructors], true);
    if (base === "Eq") this.equalities.add(family);
    for (const [ctor] of constructors) this.owners.set(ctor, base);
  }

  // Scope and shape validation is eager, including in annotations and
  // erased arguments. No unresolved globals or out-of-scope indices.
  term(raw, scope) {
    if (typeof raw === "number") {
      requireThat(Number.isInteger(raw) && raw >= 0 && raw < scope.length, "Unbound variable " + raw);
      return scope[scope.length - 1 - raw];
    }
    if (typeof raw === "string") {
      this.ensure(raw);
      requireThat(this.globals.has(raw), "Unknown or forward reference " + raw);
      this.references.add(this.owners.get(raw) || raw);
      return raw;
    }
    const tag = list(raw)[0];
    const read = value => this.term(value, scope);
    switch (tag) {
      case "sort":
        tuple(raw, 2);
        return sort(this.recordLevel(raw[1]));
      case "pi":
      case "lam": {
        tuple(raw, 4);
        const id = Symbol();
        return [tag, quantity(raw[1]), read(raw[2]), id, this.term(raw[3], [...scope, id])];
      }
      case "app":
        tuple(raw, 3);
        return application(read(raw[1]), read(raw[2]));
      case "let": {
        tuple(raw, 4);
        const id = Symbol();
        return [tag, read(raw[1]), read(raw[2]), id, this.term(raw[3], [...scope, id])];
      }
      case "rec":
        tuple(raw, 8);
        this.ensure(raw[1]);
        requireThat(this.families.has(raw[1]), "Missing recursor for " + raw[1]);
        this.references.add(this.owners.get(raw[1]) || raw[1]);
        return [tag, raw[1], level(this.recordLevel(raw[2])), list(raw[3]).map(read), read(raw[4]),
          list(raw[5]).map(read), list(raw[6]).map(read), read(raw[7])];
      default:
        throw new Error("Unsupported proof term " + tag);
    }
  }

  // Only share a completed reduction of the very same term in the same
  // lexical environment. Checking types, scope and linear use still runs
  // at every occurrence. A failed or pending reduction never enters here.
  reduce(ctx, term) {
    if (!Array.isArray(term)) return this.reduceHead(ctx, term);
    let heads = this.heads.get(ctx);
    if (!heads) this.heads.set(ctx, heads = new WeakMap());
    if (heads.has(term)) return heads.get(term);
    const result = this.reduceHead(ctx, term);
    heads.set(term, result);
    return result;
  }

  // Reduce only the head. Recursive calls are made on the actual direct
  // recursive fields, with their own indices, in constructor order.
  reduceHead(ctx, t) {
    for (;;) {
      if (typeof t === "string") {
        const declaration = this.globals.get(t);
        if (!declaration.transparent || declaration.guards?.length) return t;
        t = declaration.body;
      } else if (typeof t === "symbol") {
        const binding = ctx.get(t);
        if (!binding || binding.value === undefined) return t;
        t = binding.value;
      } else if (is(t, "let")) {
        t = substitute(t[4], t[3], t[2]);
      } else if (is(t, "app")) {
        const head = this.reduce(ctx, t[1]);
        if (!is(head, "lam")) {
          const neutral = head === t[1] ? t : application(head, t[2]);
          const [key, args] = spine(neutral);
          const def = this.globals.get(key);
          if (!def?.transparent || !def.guards?.length ||
              !def.guards.every(i => i < args.length && this.globals.get(spine(this.reduce(ctx, args[i]))[0])?.fields)) {
            return neutral;
          }
          t = apply(def.body, args);
          continue;
        }
        t = instantiate(head, t[2]);
      } else if (is(t, "rec")) {
        const [, name, u, params, motive, minors, indices, target] = t;
        const family = this.families.get(name);
        const major = this.reduce(ctx, target);
        const [head, args] = spine(major);
        const index = family.ctors.findIndex(c => c.name === head);
        if (index < 0) {
          if (this.equalities.has(name) && this.equal(ctx, params[1], indices[0])) {
            t = minors[0];
            continue;
          }
          return major === target ? t : ["rec", name, u, params, motive, minors, indices, major];
        }
        const ctor = family.ctors[index];
        const fields = args.slice(params.length);
        const bindings = substitution([...family.params, ...ctor.fields], args);
        const hypotheses = ctor.recursive.map(({ position, indices: ix }) =>
          ["rec", name, u, params, motive, minors, ix.map(term => replace(term, bindings)), fields[position]]);
        t = apply(minors[index], fields.concat(hypotheses));
      } else {
        return t;
      }
    }
  }

  // A named application can meet the same application on the other
  // side. Give congruence a chance to compare their arguments before
  // eta expansion unfolds an entire evaluator one instruction at a time.
  applicationBody(key) {
    const def = this.globals.get(key);
    return def?.transparent && !def.guards?.length && is(def.body, "app") ? def.body : key;
  }

  // One transparent wrapper may select a shared function and supply
  // some of its arguments. Compare all arguments before evaluating that
  // function. In particular, reducing a driver on an open state expands
  // both of its recursive calls at every level.
  forwards(ctx, key, values, target, expected) {
    const def = this.globals.get(key);
    if (!def?.transparent || def.guards?.length || typeof target !== "string") return false;
    let body = def.body;
    const bindings = new Map();
    let used = 0;
    while (used < values.length && is(body, "lam")) {
      bindings.set(body[3], values[used++]);
      body = body[4];
    }
    if (!is(body, "app")) return false;
    const [head, args] = spine(body);
    if (head !== target || args.length + values.length - used !== expected.length) return false;
    return args.every((x, i) => this.equal(ctx, replace(x, bindings), expected[i])) &&
      values.slice(used).every((x, i) => this.equal(ctx, x, expected[args.length + i]));
  }

  equal(ctx, left, right) {
    if (identical(left, right)) return true;
    if (typeof left === "string" && is(right, "app")) left = this.applicationBody(left);
    if (typeof right === "string" && is(left, "app")) right = this.applicationBody(right);
    // Congruence can succeed before we unfold a shared head. For example,
    // two sums blocked on the same variable may differ only in a closed
    // offset. Unfolding them first duplicates the offset in each minor.
    // Failure here is inconclusive because a function can ignore an input.
    if (is(left, "app") && is(right, "app")) {
      const [f, xs] = spine(left), [g, ys] = spine(right);
      if (f === g && xs.length === ys.length && xs.every((x, i) => this.equal(ctx, x, ys[i]))) return true;
      if (f !== g && (this.forwards(ctx, f, xs, g, ys) || this.forwards(ctx, g, ys, f, xs))) return true;
    }
    const a = this.reduce(ctx, left);
    const b = this.reduce(ctx, right);
    if (a === b) return true;
    const eq = (x, y) => this.equal(ctx, x, y);
    const same = (xs, ys) => xs.length === ys.length && xs.every((x, i) => eq(x, ys[i]));
    if (is(a, "lam") || is(b, "lam")) {
      // Eta is only used between well-typed terms.
      const fn = is(a, "lam") ? a : b;
      const other = fn === a ? b : a;
      const shape = is(other, "lam") ? other : this.reduce(ctx, this.infer(ctx, other, true).type);
      if (!is(shape, "lam") && !is(shape, "pi")) return false;
      if (fn[1] !== shape[1] || !eq(fn[2], shape[2])) return false;
      const x = binder(fn[1], fn[2]);
      return this.equal(extend(ctx, x), application(a, x.id), application(b, x.id));
    }
    if (!Array.isArray(a) || !Array.isArray(b) || a[0] !== b[0]) return false;
    switch (a[0]) {
      case "sort":
        return a[1] === b[1];
      case "pi": {
        if (a[1] !== b[1] || !eq(a[2], b[2])) return false;
        const x = binder(a[1], a[2]);
        return this.equal(extend(ctx, x), instantiate(a, x.id), instantiate(b, x.id));
      }
      case "app": {
        if (!eq(a[1], b[1])) return false;
        if (eq(a[2], b[2])) return true;
        // Proof irrelevance applies to inhabitants of a proposition,
        // never to two propositions just because both have type Prop.
        const fnTy = this.reduce(ctx, this.infer(ctx, a[1], true).type);
        return is(fnTy, "pi") && this.sortOf(ctx, fnTy[2]) === PROP;
      }
      case "rec": {
        // Comparing the applied family preserves the dependent domains of
        // proof arguments. A branch returning a proof is itself a proof.
        const family = r => apply(r[1], r[3].concat(r[6]));
        return a[1] === b[1] && a[2] === b[2] && eq(family(a), family(b)) &&
          eq(a[4], b[4]) && (a[2] === PROP || same(a[5], b[5])) &&
          (this.families.get(a[1]).level === PROP || eq(a[7], b[7]));
      }
      default:
        return false;
    }
  }

  sortOf(ctx, t) {
    const type = this.reduce(ctx, this.infer(ctx, t, true).type);
    requireThat(is(type, "sort"), "Expected a type");
    return type[1];
  }

  check(ctx, t, expected, erased, applied = 0) {
    const mode = erased || this.sortOf(ctx, expected) === PROP;
    if (is(t, "lam")) {
      const goal = this.reduce(ctx, expected);
      requireThat(is(goal, "pi") && goal[1] === t[1], "Wrong lambda quantity or expected type");
      this.sortOf(ctx, t[2]);
      requireThat(this.equal(ctx, t[2], goal[2]), "Lambda domain mismatch");
      const variable = binder(t[1], goal[2]);
      const u = this.check(extend(ctx, variable), instantiate(t, variable.id),
        instantiate(goal, variable.id), mode, Math.max(0, applied - 1));
      return mode ? none : leaveLambda(variable, u, applied);
    }
    const result = this.infer(ctx, t, mode);
    requireThat(this.equal(ctx, result.type, expected), "Type mismatch");
    return result.usage;
  }

  infer(ctx, t, erased) {
    if (typeof t === "string") return { type: this.globals.get(t).type, usage: none };
    if (typeof t === "symbol") {
      const v = ctx.get(t);
      requireThat(v !== undefined, "Unbound symbol");
      requireThat(erased || v.q !== 0, "Erased argument used at runtime");
      const linear = !erased && v.q === 1;
      return { type: v.type, usage: linear ? { used: new Set([t]), impossible: false } : none };
    }
    switch (t[0]) {
      case "sort":
        return { type: sort(raise(t[1])), usage: none };
      case "pi": {
        const domain = this.sortOf(ctx, t[2]);
        const x = binder(t[1], t[2]);
        const range = this.sortOf(extend(ctx, x), instantiate(t, x.id));
        return { type: sort(imax(domain, range)), usage: none };
      }
      case "lam": {
        this.sortOf(ctx, t[2]);
        const x = binder(t[1], t[2]);
        const result = this.infer(extend(ctx, x), instantiate(t, x.id), erased);
        return { type: pi([x], result.type), usage: erased ? none : leaveLambda(x, result.usage, 0) };
      }
      case "app": {
        const fn = this.infer(ctx, t[1], erased);
        const ty = this.reduce(ctx, fn.type);
        requireThat(is(ty, "pi"), "Expected a function");
        const arg = this.check(ctx, t[2], ty[2], erased || ty[1] === 0);
        if (ty[1] === MANY) unrestricted(arg);
        return { type: instantiate(ty, t[2]), usage: ty[1] === 1 ? sequence(fn.usage, arg) : fn.usage };
      }
      case "let": {
        this.sortOf(ctx, t[1]);
        const value = this.check(ctx, t[2], t[1], erased);
        const linear = value.used.size !== 0;
        const x = { ...binder(linear ? 1 : MANY, t[1]), value: t[2] };
        const body = this.infer(extend(ctx, x), instantiate(t, x.id), erased);
        return {
          type: substitute(body.type, x.id, t[2]),
          usage: linear ? sequence(value, discharge(x, body.usage)) : body.usage,
        };
      }
      case "rec":
        return this.inferRec(ctx, t, erased);
      default:
        throw new Error("Unknown expression");
    }
  }

  checkArgs(ctx, params, values, known = new Map()) {
    requireThat(params.length === values.length, "Wrong argument count");
    const replacements = new Map(known);
    params.forEach(({ id, type }, i) => {
      this.check(ctx, values[i], replace(type, replacements), true);
      replacements.set(id, values[i]);
    });
    return replacements;
  }

  inferRec(ctx, t, erased) {
    const [, name, u, params, motive, minors, indices, major] = t;
    const family = this.families.get(name);
    const large = name === "Empty" || this.equalities.has(name);
    requireThat(family.level !== PROP || u === PROP || large, "Forbidden large elimination");
    requireThat(family.ctors.length === minors.length, "Wrong number of recursor branches");
    const bindings = this.checkArgs(ctx, family.params, params);
    this.checkArgs(ctx, family.indices, indices, bindings);
    const majorType = apply(name, params.concat(family.indices.map(i => i.id)));
    const target = binder(large ? 0 : MANY, majorType);
    const motiveType = replace(pi([...family.indices, target], sort(u)), bindings);
    this.check(ctx, motive, motiveType, true);

    const erasedResult = erased || u === PROP;
    const demand = this.check(ctx, major, apply(name, params.concat(indices)), large || erasedResult);
    const branches = family.ctors.map((ctor, i) => {
      const args = ctor.fields.map(x => x.id);
      const hypotheses = ctor.recursive.map(field => binder(ctor.fields[field.position].q,
        apply(motive, [...field.indices, args[field.position]])));
      const result = apply(motive, [...ctor.indices, apply(ctor.name, params.concat(args))]);
      const minorType = replace(pi([...ctor.fields, ...hypotheses], result), bindings);
      return this.check(ctx, minors[i], minorType, erasedResult, args.length + hypotheses.length);
    });

    let usage = none;
    if (!erasedResult) {
      if (family.recursive) {
        branches.forEach(unrestricted);
        usage = demand;
      } else {
        usage = sequence(demand, alternatives(branches));
      }
    }
    return { type: apply(motive, [...indices, major]), usage };
  }

  telescope(raw, initial) {
    let ctx = initial;
    const variables = list(raw).map(entry => {
      const [q, type] = tuple(entry, 2);
      const x = binder(q, this.term(type, [...ctx.keys()]));
      x.level = this.sortOf(ctx, x.type);
      ctx = extend(ctx, x);
      return x;
    });
    return { variables, ctx };
  }

  inductive(decl, derived = false) {
    const refs = this.inductives([decl], derived);
    for (const key of refs[0]) this.references.add(key);
  }

  // Only already checked containers can carry nested children. The
  // recursive parameters of this block must be the original variables in
  // order. A reference in a domain, an index or an unknown slot fails.
  positive(t, occurs, self) {
    if (!occurs(t)) return true;
    if (is(t, "pi")) return !occurs(t[2]) && this.positive(t[4], occurs, self);
    const [head, args] = spine(t);
    if (occurs(head)) return self(head, args);
    const positive = this.families.get(head)?.positive;
    return args.every((x, i) => !occurs(x) || (positive?.[i] && this.positive(x, occurs, self)));
  }

  inductives(block, derived = false) {
    const outside = this.references;
    const groups = new Map();
    // Parse every header against the previous environment.
    for (const decl of block) {
      const [tag, name, rawParams, rawIndices, u, rawCtors] = tuple(decl, 6);
      this.fresh(name, derived);
      requireThat(tag === "ind" && !groups.has(name), "Invalid family block");
      if (largeElimination.has(name)) assert.deepEqual(decl, largeElimination.get(name));
      this.references = new Set();
      const parameters = this.telescope(rawParams, EMPTY);
      const params = parameters.variables;
      const indices = this.telescope(rawIndices, parameters.ctx).variables;
      groups.set(name, { params, indices, level: level(this.recordLevel(u)), rawCtors: list(rawCtors), ctx: parameters.ctx,
        references: this.references, recursive: false, positive: params.map(() => true) });
    }
    const names = [...groups.keys()];
    for (const [name, family] of groups) {
      family.group = names;
      this.globals.set(name, { type: pi([...family.params, ...family.indices], sort(family.level)) });
    }

    const occurs = t => names.some(name => mentions(t, name));
    for (const [name, family] of groups) {
      this.references = family.references;
      const { params, indices, level: u } = family;
      const uniform = (head, args) => {
        const target = groups.get(head);
        requireThat(target && !args.some(occurs), "Non-positive recursive occurrence");
        requireThat(params.length === target.params.length && args.length === params.length + target.indices.length &&
          params.every((p, i) => p.id === args[i]), "Non-uniform recursive parameters");
        return true;
      };
      family.ctors = family.rawCtors.map(raw => {
        const [ctorName, rawArgs, rawResult] = tuple(raw, 3);
        const { ctx, variables: fields } = this.telescope(rawArgs, family.ctx);
        const recursive = [];
        fields.forEach(({ q, type, level: fieldLevel }, position) => {
          requireThat(u === PROP || imax(fieldLevel, u) === u, "Constructor field exceeds universe");
          if (!occurs(type)) return;
          family.recursive = true;
          requireThat(q !== 1, "Linear recursive field");
          requireThat(this.positive(type, occurs, uniform), "Non-positive recursive occurrence");
          const [head, args] = spine(type);
          if (!this.nested) requireThat(head === name, "Non-positive or nested recursion");
          if (head === name) recursive.push({ position, indices: args.slice(params.length) });
        });
        const result = list(rawResult).map(t => this.term(t, [...ctx.keys()]));
        requireThat(!result.some(occurs), "Inductive in constructor result index");
        this.checkArgs(ctx, indices, result);
        const resultType = apply(name, [...params.map(p => p.id), ...result]);
        return { name: ctorName, type: pi([...params, ...fields], resultType), fields, indices: result, recursive };
      });
    }
    // Constructors become available only after every member has passed.
    for (const [name, family] of groups) {
      for (const ctor of family.ctors) {
        this.fresh(ctor.name, derived);
        this.globals.set(ctor.name, ctor);
        this.owners.set(ctor.name, name);
      }
      this.families.set(name, family);
    }
    // Recompute parameter variance. A negative position can propagate
    // through several members before it reaches the outer family.
    let changed;
    do {
      changed = false;
      for (const family of groups.values()) {
        family.params.forEach(({ id }, k) => {
          if (!family.positive[k]) return;
          const uses = t => mentions(t, id);
          const safe = t => this.positive(t, uses, (h, xs) => h === id && xs.length === 0);
          if (!family.params.slice(k + 1).every(p => safe(p.type)) ||
              family.indices.some(i => uses(i.type)) ||
              family.ctors.some(c => c.indices.some(uses) || c.fields.some(f => !safe(f.type)))) {
            family.positive[k] = false;
            changed = true;
          }
        });
      }
    } while (changed);
    this.references = outside;
    return [...groups.values()].map(family => family.references);
  }

  // Opaque signatures are the only part of the group visible during
  // typing. Check termination before making a single equation available.
  functions(block, proof) {
    const members = new Map();
    for (const decl of block) {
      const [, name, signature, , transparent] = decl;
      this.fresh(name);
      requireThat(!members.has(name) && (proof || typeof transparent === "boolean"), "Invalid recursive signature");
      this.references = new Set();
      const type = this.term(signature, []);
      const u = this.sortOf(EMPTY, type);
      requireThat(!proof || u === PROP, "Theorem must state a proposition");
      members.set(name, { type, references: this.references });
    }
    for (const [name, member] of members) this.globals.set(name, { type: member.type });
    for (const [, name, , raw, transparent] of block) {
      const member = members.get(name);
      this.references = member.references;
      member.body = this.term(raw, []);
      unrestricted(this.check(EMPTY, member.body, member.type, proof));
      member.transparent = !proof && transparent;
    }
    verifyDescent(this, members);
    for (const [name, positions] of block[0].at(-1)) {
      const member = members.get(name);
      assert.deepEqual(positions, [...member.guards].sort((a, b) => a - b), "Incorrect structural arguments");
      this.globals.set(name, { type: member.type, body: member.body, transparent: member.transparent, guards: positions });
    }
    this.heads = new WeakMap();
    return [...members.values()].map(m => m.references);
  }

  declare(decl) {
    const [tag, name] = list(decl);
    this.references = new Set();
    this.fresh(name);
    switch (tag) {
      case "ind":
        this.inductive(decl);
        break;
      case "opaque": {
        tuple(decl, 4);
        const { variables } = this.telescope(decl[2], EMPTY);
        // Abstract effect families have no inhabitants or elimination rules
        // supplied by the checker. They cannot be used as proof axioms.
        requireThat(decl[3] !== PROP, "Opaque proposition");
        this.globals.set(name, { type: pi(variables, sort(this.recordLevel(decl[3]))) });
        break;
      }
      case "theorem":
      case "def": {
        const proof = tag === "theorem";
        tuple(decl, proof ? 4 : 5);
        requireThat(proof || typeof decl[4] === "boolean", "Missing transparency");
        this.parameters = new Map();
        const type = this.term(decl[2], []);
        const arity = this.parameters.size;
        const bounds = Array.from({ length: arity }, (_, i) => i);
        requireThat(bounds.every(i => this.parameters.has(i)), "Unused universe parameter");
        const u = this.sortOf(EMPTY, type);
        requireThat(!proof || u === PROP, "Theorem must state a proposition");
        const body = this.term(decl[3], []);
        unrestricted(this.check(EMPTY, body, type, proof));
        requireThat(arity === this.parameters.size, "Universe variable escapes its signature");
        const transparent = !proof && decl[4];
        if (arity === 0) {
          this.globals.set(name, { type, body, transparent });
        } else {
          const scheme = { signature: decl[2], raw: decl[3], proof, transparent,
            bounds: bounds.map(i => this.parameters.get(i)) };
          this.instantiate(name, scheme, Array(arity).fill(0));
          this.schemes.set(name, scheme);
        }
        this.parameters = undefined;
        break;
      }
      default:
        throw new Error("Unsupported declaration " + tag);
    }
  }
}

// Each actual argument carries an origin in the caller. Positive entries
// are unchanged parameters, negative entries are proper subterms, zero
// means unknown. Binder symbols, never names or offsets, identify locals.
function verifyDescent(checker, members) {
  const recursive = t => [...members.keys()].some(key => mentions(t, key));
  const annotation = t => requireThat(!recursive(t), "Recursive reference in a type or motive");
  const edges = [];

  for (const member of members.values()) {
    member.guards = new Set();
    member.inputs = new Map();
    member.arity = 0;
    let t = member.body;
    while (is(t, "lam")) {
      annotation(t[2]);
      member.arity++;
      if (checker.families.has(spine(t[2])[0])) member.inputs.set(t[3], member.arity);
      t = t[4];
    }
    member.expression = t;
  }

  function callback(t) {
    const [fn, args] = spine(t);
    return (members.has(fn) && args.length < members.get(fn).arity) ||
      (is(fn, "lam") && !args.length && recursive(fn));
  }

  for (const [caller, member] of members) {
    function inspect(t, locals, forwarding) {
      const [head, args] = spine(t);
      const visit = value => inspect(value, locals, forwarding);
      const strict = arg => {
        if (!callback(arg)) return visit(arg);
        const [fn, captures] = spine(arg);
        if (is(fn, "lam")) annotation(fn[2]);
        captures.forEach(visit);
      };
      const applied = (fn, supplied, scope, expected) => {
        let i = 0;
        while (i < supplied.length && is(fn, "lam")) {
          annotation(fn[2]);
          fn = instantiate(fn, supplied[i++]);
        }
        return inspect(apply(fn, supplied.slice(i)), scope, expected);
      };
      if (typeof head === "symbol") {
        const actual = forwarding.get(head);
        if (actual) {
          assert.deepEqual(args.slice(0, actual.length), actual, "Changed callback in recursive traversal");
          args.slice(actual.length).forEach(visit);
          return 0;
        }
        args.forEach(visit);
        return args.length ? 0 : locals.get(head) || 0;
      }
      if (members.has(head)) {
        const n = members.get(head).arity;
        const origins = args.map(visit);
        edges.push({ caller, callee: head, via: Array.from({ length: n }, (_, i) => origins[i] || 0) });
        return 0;
      }
      if (typeof head === "string") {
        const prior = checker.globals.get(head);
        if (args.some(callback) && prior.transparent && !prior.guards && is(prior.body, "lam")) {
          args.forEach(strict);
          return applied(prior.body, args, locals, forwarding);
        }
        args.forEach(visit);
        return 0;
      }
      if (is(head, "lam") && args.length) {
        args.forEach(strict);
        return applied(head, args, locals, forwarding);
      }
      if (is(head, "rec")) {
        const [, family, , params, motive, minors, indices, target] = head;
        [motive, ...params, ...indices].forEach(annotation);
        const origin = -Math.abs(visit(target));
        const thread = args.some(callback);
        args.forEach(thread ? strict : visit);
        const branches = checker.families.get(family).ctors.map((ctor, i) => {
          let body = minors[i];
          const env = new Map(locals), ihs = new Map(forwarding);
          for (let k = 0; k < ctor.fields.length + ctor.recursive.length; k++) {
            if (!is(body, "lam")) {
              requireThat(!thread, "Unverified higher-order branch");
              inspect(body, env, ihs);
              return 0;
            }
            annotation(body[2]);
            if (k < ctor.fields.length) env.set(body[3], origin);
            else if (thread) ihs.set(body[3], args);
            body = body[4];
          }
          return applied(body, thread ? args : [], env, ihs);
        });
        if (args.length && !thread) return 0;
        return branches.length ? branches.reduce((x, y) =>
          x === y ? x : Math.abs(x) === Math.abs(y) ? Math.abs(x) : 0) : 0;
      }
      if (args.length) {
        [head, ...args].forEach(visit);
        return 0;
      }
      if (is(head, "let")) {
        annotation(head[1]);
        return inspect(head[4], new Map(locals).set(head[3], visit(head[2])), forwarding);
      }
      if (is(head, "lam")) {
        annotation(head[2]);
        inspect(head[4], new Map(locals).set(head[3], 0), forwarding);
      } else {
        annotation(head);
      }
      return 0;
    }
    inspect(member.expression, member.inputs, new Map());
  }

  // Close call graphs by composition. Every idempotent self-path must
  // strictly reduce at least one argument in its original position.
  const follow = (a, b) => b.map(x => {
    const old = a[Math.abs(x) - 1] || 0;
    return x < 0 ? -Math.abs(old) : old;
  });
  const seen = new Set(), work = edges.slice();
  for (const path of work) {
    const { caller, callee, via } = path;
    const key = JSON.stringify([caller, callee, via]);
    if (seen.has(key)) continue;
    seen.add(key);
    if (caller === callee && follow(via, via).every((x, j) => x === via[j])) {
      const strict = via.flatMap((x, i) => x === -(i + 1) ? [i] : []);
      requireThat(strict.length, "Recursive cycle without descent in " + caller);
      strict.forEach(i => members.get(caller).guards.add(i));
    }
    for (const edge of edges) {
      if (edge.callee === caller) work.push({ caller: edge.caller, callee, via: follow(edge.via, via) });
    }
  }
}

// Fix the ordered v1 prelude independently of the producer. The fingerprint
// checks identity only. Every declaration, including every prelude proof,
// must still typecheck from an empty environment.
const legacySize = 48;
const standard = [
  { module: "FormElm.Integer", version: 5, size: 21, hash: "6b8a4bf55929f311f95eedc9e218292dd3f477bef203621d776d24a72beaa688" },
  { module: "FormElm.Sequence", version: 6, size: 27, hash: "579a760a40efb05e02b5f8a70b358927e00ab29931ee78ddc0a845c84d3dead3" },
  { module: "FormElm.Text", version: 7, size: 37, hash: "5b80c5860ff87fe16886e4553f4c48ec6a48d8230ee328801bba5e6b7a1971e4" },
  { module: "FormElm.Count", version: 8, size: 15, hash: "a2ccffe466ba808a71f2565a7e0b93dc0cc03818f7effc0bc4c2f750f00be23d" },
];
const preludeSize = standard.reduce((start, model) => start + model.size, legacySize);

function embedded(declarations, name) {
  let start = legacySize;
  for (const model of standard) {
    if (model.module === name) return declarations.slice(start, start + model.size);
    start += model.size;
  }
  return null;
}

const preludeFingerprint = "b6b73385d39460b1cb9a11a2dc407487ef9200015a6ecd61ddb40a8a8627bc90";

function digest(text) {
  return require("node:crypto").createHash("sha256").update(text).digest("hex");
}

// Signed arithmetic can install its checked companion immediately before
// the first module needing it. Only this precise block can be omitted
// from that module's ownership report. The main loop rechecks every term.
const linearHome = "formelm/standard:LinearProofs";
const linearSize = 63;
const linearHash = "3b12a41c40779b104e8bcd6fb336e0cfa50e8396ef84ed4cb34434d11b56c441";

function sourceEntries(declarations, start, end, version = 13) {
  if (version >= 13 && start < end &&
      declarations[start]?.[1] === linearHome + ":value:formelmProofModule__") {
    const next = start + linearSize;
    requireThat(next <= end && digest(JSON.stringify(declarations.slice(start, next))) === linearHash,
      "Changed or incomplete signed arithmetic proofs");
    start = next;
  }
  return declarations.slice(start, end);
}

// Check every declaration's owner and namespace before comparing the short
// names in the per-module report. Only interned records belong to no source.
function ownedEntries(module, entries) {
  const home = module.identity;
  requireThat(typeof home === "string" && /^[^:/]+\/[^:/]+:[^:]+$/.test(home)
    && home.split(":")[1] === module.name, "Invalid module identity " + home);
  const local = (id, role) => {
    const prefix = home + ":" + role + ":";
    requireThat(typeof id === "string" && id.startsWith(prefix) && id.length > prefix.length
      && !id.slice(prefix.length).includes(":"), "Wrong declaration identity " + id + " in " + home);
    return id.slice(prefix.length);
  };
  const constructors = new Set(list(module.recordConstructors));
  requireThat(constructors.size === module.recordConstructors.length, "Duplicate record constructors");
  const result = [];
  for (const [tag, id, ...rest] of entries) {
    if (tag === "ind" && id.startsWith("$Rec:")) {
      const ctors = list(rest[3]);
      requireThat(ctors.length === 1 && ctors[0][0] === "$MkRec:" + id.slice(5), "Wrong record constructor");
      result.push([tag, id, ...rest]);
      continue;
    }
    if (tag === "ind") {
      for (const ctor of list(rest[3])) local(ctor[0], "value");
    }
    const role = tag === "ind" || (tag === "def" && id.startsWith(home + ":type:")) ? "type" : "value";
    const name = local(id, role);
    if (role === "value" && tag === "def" && constructors.delete(name)) {
      requireThat(entries.some(d => d[0] === "def" && d[1] === home + ":type:" + name),
        "Missing record alias " + id);
      continue;
    }
    if (tag === "def") {
      requireThat((role === "type") === /^\p{Lu}/u.test(name), "Wrong namespace for " + id);
    }
    result.push([tag, name, ...rest]);
  }
  requireThat(!constructors.size, "Missing record constructors");
  return result;
}

function checkReport(module, entries, legacy) {
  const { name, certified, definitions, indexed, theorems, assumptions, uncertified } = module;
  assert.deepEqual(assumptions, [], name + " requires assumptions");
  assert.deepEqual(uncertified, [], name + " has uncertified declarations");
  const expected = new Map();
  for (const [tag, names] of [["source", certified], ["def", definitions], ["ind", indexed]]) {
    for (const id of list(names)) {
      requireThat(!expected.has(id), "Repeated declaration in " + name);
      expected.set(id, tag);
    }
  }
  // A matching data declaration may reuse the primitive Peano family.
  if (legacy && expected.get("Nat") === "source") expected.delete("Nat");
  const claims = [];
  for (const [tag, id, type] of entries) {
    if (tag === "theorem") {
      claims.push({ name: id, type });
    } else if (tag === "ind" && id.startsWith("$Rec:")) {
      continue;
    } else {
      const kind = expected.get(id);
      requireThat(kind === tag || (kind === "source" && (tag === "def" || tag === "ind")),
        "Unexpected " + tag + " " + id + " in " + name);
      expected.delete(id);
    }
  }
  requireThat(!expected.size, "Missing declarations in " + name + ": " + [...expected.keys()].join(", "));
  assert.deepEqual(claims, theorems, "The theorem statements in " + name + " differ from their derivations");
}

// These are Core proofs over the caller's locals and branch hypotheses.
// Checking that a hypothesis describes the original source branch is the
// bridge's job. Replay checks the proposition, its instantiation, the
// calling declaration and the proof, without rerunning any tactic.
function checkContracts(checker, modules, declarations) {
  const specs = new Map();
  const bodies = new Map(declarations.filter(d => d[0] === "def").map(d => [d[1], d[3]]));
  const wrap = (tag, params, goal) => list(params).reduceRight((body, param) => {
    const [q, type] = tuple(param, 2);
    return [tag, quantity(q), type, body];
  }, goal);
  for (const module of modules) {
    const contracts = list(module.contracts ?? []);
    assert.deepEqual(contracts.map(c => c.target), module.refinements ?? [], "Missing contract specification");
    for (const spec of contracts) {
      const { target, parameters, goal } = spec;
      requireThat(!specs.has(target) && bodies.has(target) && target.includes(":value:"),
        "Unknown or duplicate contract " + target);
      let tail = spec.type;
      for (const binder of list(parameters)) {
        requireThat(is(tail, "pi"), "Contract arity mismatch");
        assert.deepEqual(tuple(binder, 2), tail.slice(1, 3), "Contract parameter mismatch");
        tail = tail[3];
      }
      requireThat(!is(tail, "pi") && parameters.some(b => b[0] !== 0), "Incomplete contract");
      const signature = checker.term(spec.type, []);
      checker.sortOf(EMPTY, signature);
      requireThat(checker.equal(EMPTY, signature, checker.globals.get(target).type), "Wrong contract signature");
      const predicate = checker.term(wrap("pi", parameters, goal), []);
      requireThat(checker.sortOf(EMPTY, predicate) === PROP, "Expected a proposition");
      specs.set(target, spec);
    }
  }

  const proved = new Map();
  for (const module of modules) {
    for (const call of list(module.checks ?? [])) {
      const { caller, target, line, context, body } = call;
      const spec = specs.get(target);
      requireThat(spec && bodies.has(caller) && caller.startsWith(module.identity + ":value:")
        && Number.isInteger(line) && line >= 0, "Invalid contract caller or target");
      const args = list(call.arguments);
      requireThat(args.length === spec.parameters.length, "Incomplete contract application");
      const claim = wrap("pi", context, apply(wrap("lam", spec.parameters, spec.goal), args));
      const type = checker.term(claim, []);
      requireThat(checker.sortOf(EMPTY, type) === PROP, "Invalid contract application");
      unrestricted(checker.check(EMPTY, checker.term(body, []), type, true));
      if (!proved.has(caller)) proved.set(caller, new Set());
      proved.get(caller).add(target);
    }
  }

  // Each surviving reference must have evidence from that caller. Lifting
  // may drop dead branches or duplicate a fallback, so counts can differ.
  for (const [caller, body] of bodies) {
    for (const target of specs.keys()) {
      if (mentions(body, target)) {
        requireThat(proved.get(caller)?.has(target), "Missing call proof for " + target + " in " + caller);
      }
    }
  }
}

// A fixed natural index can force a single constructor. Verify both
// representations and independently check that the adapter passes every
// field of the input product to that constructor, in order.
function forced(checker, domain) {
  const [name, args] = spine(domain);
  const family = checker.families.get(name);
  if (!family || family.indices.length !== 1 || family.indices[0].type !== "Nat") return;
  const natural = t => t === "Zero" ? 0 : is(t, "app") && t[1] === "Succ" ? 1 : undefined;
  const index = natural(args[family.params.length]);
  if (index === undefined) return;
  const possible = family.ctors.filter(c => natural(c.indices[0]) !== 1 - index);
  if (possible.length === 1 && natural(possible[0].indices[0]) === index) {
    return [family, possible[0]];
  }
}

function checkInjection(checker, ctx, field, binding, [family, ctor]) {
  const [name, values] = spine(field);
  requireThat(name === ctor.name, "Wrong constructor in adapter");
  const fields = ctor.fields.map((f, i) => [f, values[family.params.length + i]]);
  const visible = fields.filter(([f]) => f.q !== 0);
  for (const [f] of fields) {
    if (f.q === 0) {
      const [head, args] = spine(ctor.indices[0]);
      requireThat(head === "Succ" && args[0] === f.id, "Unconstrained erased field in adapter");
    }
  }
  let { type, id } = binding;
  if (!visible.length) requireThat(type === "Unit", "Expected the empty product");
  for (const [i, [, actual]] of visible.entries()) {
    if (i === visible.length - 1) {
      requireThat(checker.equal(ctx, actual, id), "Wrong final adapter field");
    } else {
      const [pair, types] = spine(type);
      requireThat(pair === "Pair" && types.length === 2, "Expected a product in adapter");
      requireThat(checker.equal(ctx, actual, apply("tupleFirst", [...types, id])), "Wrong adapter field");
      id = apply("tupleSecond", [...types, id]);
      type = types[1];
    }
  }
}

function checkAdapters(checker, modules) {
  for (const module of modules) {
    const remaining = new Map();
    const logical = new Set(list(module.logical));
    requireThat(logical.size === module.logical.length, "Duplicate proof-only name");
    for (const name of module.definitions) {
      if (logical.delete(name)) continue;
      const key = module.identity + ":value:" + name;
      let signature = checker.globals.get(key).type;
      const domains = [];
      while (is(signature, "pi")) {
        domains.push({ q: signature[1], shape: signature[1] === 0 ? null : forced(checker, signature[2]) });
        signature = signature[4];
      }
      if (domains.some(d => d.shape)) remaining.set(key, domains);
    }
    requireThat(!logical.size, "Unknown proof-only definition");
    for (const adapter of list(module.adapters)) {
      const { target } = adapter;
      const domains = remaining.get(target);
      requireThat(remaining.delete(target), "Unexpected adapter for " + target);
      const type = checker.term(adapter.type, []);
      requireThat(checker.sortOf(EMPTY, type) !== PROP, "Cannot execute a proof");
      const via = checker.term(adapter.via, []);
      const result = checker.term(adapter.result, []);
      unrestricted(checker.check(EMPTY, via, type, false));
      unrestricted(checker.check(EMPTY, result, type, false));
      let ctx = EMPTY, body = via;
      const variables = [];
      while (is(body, "lam")) {
        const param = { q: body[1], type: body[2], id: body[3] };
        variables.push(param);
        ctx = extend(ctx, param);
        body = body[4];
      }
      const [head, args] = spine(body);
      requireThat(head === target && args.length === variables.length &&
        args.length === domains.findLastIndex(d => d.shape) + 1, "Incorrect adapter target or arity");
      for (const [i, x] of variables.entries()) {
        requireThat(x.q === domains[i].q, "Changed argument quantity");
        if (domains[i].shape) checkInjection(checker, ctx, args[i], x, domains[i].shape);
        else requireThat(args[i] === x.id, "Adapter replaced a parameter");
      }
      requireThat(checker.equal(EMPTY, via, result), "Adapter does not implement " + target);
    }
    requireThat(!remaining.size, "Missing adapter for " + [...remaining.keys()].join(", "));
  }
}

// Re-establish the portable interval on executable declarations. Use
// mathematical BigInts and the replay checker's own fresh symbols. An
// intermediate must fit even when a later expression cancels it out.
function checkIntegerRanges(checker, modules, range) {
  assert.deepEqual(range, [-Number.MAX_SAFE_INTEGER, Number.MAX_SAFE_INTEGER], "Wrong Elm integer range");
  const hi = BigInt(range[1]), lo = -hi;
  const full = [lo, hi];
  const min = (x, y) => x < y ? x : y;
  const max = (x, y) => x > y ? x : y;
  const prefix = "formelm/standard:FormElm.Integer:value:";
  const name = t => typeof t === "string" && t.startsWith(prefix) ? t.slice(prefix.length) : null;
  const count = "formelm/standard:FormElm.Count:value:";
  const text = "formelm/standard:FormElm.Text:value:";
  const lengthSlots = new Map();
  const sumFacts = Symbol("bounds on sums");
  function lengthSlot(variable) {
    if (!lengthSlots.has(variable)) lengthSlots.set(variable, Symbol("length"));
    return lengthSlots.get(variable);
  }
  const point = x => [x, x];
  const checked = (x, y) => {
    requireThat(lo <= x && y <= hi, "Integer result outside the exact Elm range");
    return [x, y];
  };
  const literal = bits => {
    if (name(bits) === "One") return 1n;
    requireThat(is(bits, "app") && ["Even", "Odd"].includes(name(bits[1])), "Invalid integer literal");
    return 2n * literal(bits[2]) + (name(bits[1]) === "Odd" ? 1n : 0n);
  };

  function textLength(scope, value) {
    if (typeof value === "symbol") return scope.get(lengthSlot(value)) || [0n, hi];
    const [ctor, fields] = spine(value);
    if (ctor !== text + "Text") return [0n, hi];
    let xs = fields[0], size = 0n;
    for (;;) {
      const [tag, items] = spine(xs);
      if (tag === "Nil") return point(size);
      if (tag !== "Cons") return [0n, hi];
      const [letter, code] = spine(items[1]);
      if (letter !== text + "Letter") return [0n, hi];
      const [bits, digits] = spine(code[0]);
      if (name(bits) === "Positive") size += literal(digits[0]) > 65535n ? 2n : 1n;
      else if (name(bits) === "ZeroInt") size++;
      else return [0n, hi];
      xs = items[2];
    }
  }

  function restrict(scope, test, yes) {
    const [op, args] = spine(test);
    const [left, right] = args;
    if (op === "notBool" && args.length === 1) return restrict(scope, left, !yes);
    if (args.length !== 2) return scope;
    if (op === (yes ? "andBool" : "orBool")) return restrict(restrict(scope, left, yes), right, yes);
    const compare = name(op);
    if (!["equal", "below", "noGreater"].includes(compare)) return scope;
    const next = new Map(scope);
    function refine(variable, other, first) {
      let fallback = full;
      if (typeof variable !== "symbol") {
        const [op, args] = spine(variable);
        if (op !== text + "length" || args.length !== 1 || typeof args[0] !== "symbol") return;
        variable = lengthSlot(args[0]);
        fallback = [0n, hi];
      }
      const [a, b] = visit(scope, other);
      let [lower, upper] = next.get(variable) || fallback;
      if (compare === "equal") {
        if (yes) {
          lower = max(lower, a);
          upper = min(upper, b);
        } else if (a === b) {
          if (a === lower) lower++;
          if (a === upper) upper--;
        }
      } else {
        const strict = (compare === "below") === yes ? 1n : 0n;
        if (first === yes) upper = min(upper, b - strict);
        else lower = max(lower, a + strict);
      }
      if (lower <= upper) next.set(variable, [lower, upper]);
    }
    refine(left, right, true);
    refine(right, left, false);
    if (compare !== "equal") {
      const [variable, rest] = typeof left === "symbol" ? [left, right] : [right, left];
      const [fn, difference] = spine(rest);
      if (typeof variable === "symbol" && name(fn) === "subtract" && difference.length === 2 &&
          typeof difference[1] === "symbol") {
        const upper = yes === (left === variable);
        const interval = visit(scope, difference[0]);
        const fact = { x: variable, y: difference[1], upper, bound: interval[upper ? 1 : 0] };
        next.set(sumFacts, [...(scope.get(sumFacts) || []), fact]);
      }
    }
    return next;
  }

  function visit(scope, term) {
    if (typeof term === "symbol") return scope.get(term) || full;
    if (typeof term === "string") {
      if (name(term) === "ZeroInt") return point(0n);
      requireThat(term !== count + "multiply" && term !== count + "toInt", "Partial arithmetic operation");
      requireThat(!name(term) || ["equal", "below", "noGreater", "minimum", "maximum", "negate"].includes(name(term)),
        "Unsupported or partial integer operation");
      return full;
    }
    switch (term[0]) {
      case "lam":
        visit(scope, term[4]);
        return full;
      case "let":
        return visit(new Map(scope).set(term[3], visit(scope, term[2])), term[4]);
      case "rec": {
        visit(scope, term[7]);
        if (term[1] === "Bool") {
          const [a, b] = visit(restrict(scope, term[7], false), term[5][0]);
          const [c, d] = visit(restrict(scope, term[7], true), term[5][1]);
          return [min(a, c), max(b, d)];
        }
        for (const branch of term[5]) visit(scope, branch);
        return full;
      }
      case "app": {
        const [head, args] = spine(term);
        const op = name(head);
        if (head === text + "length" || head === text + "code" || head === count + "toInt") {
          visit(scope, args[0]);
          if (head === text + "code") return [0n, 0x10ffffn];
          const size = textLength(scope, args[0]);
          if (head === text + "length") return size;
          requireThat(size[1] <= 15n, "Decimal input may exceed the exact Elm range");
          return full;
        }
        if (head === count + "length" && args.length === 2) {
          visit(scope, args[1]);
          return [0n, hi];
        }
        if (head === count + "multiply" && args.length === 2) {
          const x = visit(scope, args[0]);
          const y = visit(scope, args[1]);
          const products = x.flatMap(a => y.map(b => a * b));
          return checked(products.reduce(min), products.reduce(max));
        }
        if (op === "Positive" || op === "Negative") {
          const n = (op === "Positive" ? 1n : -1n) * literal(args[0]);
          return checked(n, n);
        }
        if (op === "negate") {
          const [a, b] = visit(scope, args[0]);
          return [-b, -a];
        }
        if (args.length === 2 && ["add", "subtract", "minimum", "maximum"].includes(op)) {
          const [a, b] = visit(scope, args[0]);
          const [c, d] = visit(scope, args[1]);
          if (op === "add") {
            let lower = a + c, upper = b + d;
            for (const fact of scope.get(sumFacts) || []) {
              if ((args[0] === fact.x && args[1] === fact.y) || (args[0] === fact.y && args[1] === fact.x)) {
                if (fact.upper) upper = min(upper, fact.bound);
                else lower = max(lower, fact.bound);
              }
            }
            return checked(lower, upper);
          }
          if (op === "subtract") return checked(a - d, b - c);
          const combine = op === "minimum" ? min : max;
          return [combine(a, c), combine(b, d)];
        }
        visit(scope, head);
        for (const arg of args) visit(scope, arg);
        return full;
      }
      default:
        return full;
    }
  }

  for (const mod of modules) {
    const logical = new Set(mod.logical);
    for (const local of mod.certified.concat(mod.definitions)) {
      const entry = checker.globals.get(mod.identity + ":value:" + local);
      if (entry && entry.body !== undefined && !logical.has(local)) visit(EMPTY, entry.body);
    }
  }
}

function audit(certificate, sample) {
  const start = sample && performance.now();
  const version = ["", "formelm-core-v1", "formelm-core-v2", "formelm-core-v3", "formelm-core-v4",
    "formelm-core-v5", "formelm-core-v6", "formelm-core-v7", "formelm-core-v8", "formelm-core-v9", "formelm-core-v10",
    "formelm-core-v11", "formelm-core-v12", "formelm-core-v13"].indexOf(certificate.format);
  requireThat(version >= 1, "Unsupported certificate version");
  const legacy = version === 1;
  const executable = version >= 3;
  const instances = version >= 4;
  const integers = version >= 5;
  const declarations = list(certificate.declarations);
  const modules = list(certificate.modules);
  requireThat(modules.length > 0, "Missing modules");
  let offset = legacySize;
  requireThat(digest(JSON.stringify(declarations.slice(0, offset))) === preludeFingerprint, "Changed or missing v1 prelude");
  for (const model of standard) {
    if (model.version <= version) {
      requireThat(digest(JSON.stringify(embedded(declarations, model.module))) === model.hash,
        "Changed or missing " + model.module + " prelude");
      offset += model.size;
    }
  }
  const prefix = declarations.slice(0, offset);

  const checker = new Checker(instances ? prefix : [], version >= 9, version >= 12);
  const boundaries = modules.map(m => m.through);
  const seen = new Set();
  for (const module of modules) {
    requireThat(typeof module.name === "string" && module.name.length && !seen.has(module.name),
      "Duplicate or missing module");
    seen.add(module.name);
    requireThat(!standard.some(lib => lib.version <= version && module.identity === "formelm/standard:" + lib.module),
      "Cannot redeclare a checked library module");
    const end = module.through;
    requireThat(Number.isInteger(end) && offset <= end && end <= declarations.length,
      "Invalid declaration boundary");
    requireThat(version < 13 || module.identity !== linearHome, "Cannot redeclare signed arithmetic proofs");
    const entries = sourceEntries(declarations, offset, end, version);
    checkReport(module, legacy ? entries : ownedEntries(module, entries), legacy);
    offset = end;
  }
  requireThat(offset === declarations.length, "Trailing declarations");
  const checked = [];
  const checking = sample && performance.now();
  if (sample) sample.groups = [];
  for (let offset = 0; offset < declarations.length;) {
    const begin = sample && performance.now();
    const first = offset;
    const decl = declarations[offset];
    try {
      const [kind, name] = list(decl);
      if (kind === "ind" && decl.length === 7) {
        const names = list(decl[6]);
        requireThat(version >= 9 && names.length > 1, "Invalid mutual block");
        const block = declarations.slice(offset, offset + names.length);
        requireThat(block.length === names.length && !boundaries.some(end => offset < end && end < offset + names.length),
          "Mutual block crosses a declaration boundary");
        block.forEach((d, i) => {
          tuple(d, 7);
          requireThat(d[0] === "ind" && d[1] === names[i], "Wrong mutual member");
          assert.deepEqual(d[6], names, "Inconsistent mutual group");
        });
        const deps = checker.inductives(block.map(d => d.slice(0, 6)));
        block.forEach((d, i) => {
          deps[i].delete(d[1]);
          checked.push({ kind, name: d[1], signature: d.slice(2), dependencies: [...deps[i]].sort(), assumptions: [] });
        });
        offset += block.length;
      } else if ((kind === "def" && decl.length === 6) || (kind === "theorem" && decl.length === 5)) {
        const proof = kind === "theorem";
        const keys = list(decl.at(-1));
        requireThat(version >= (proof ? 11 : 10) && keys.length, "Invalid recursive group");
        const block = declarations.slice(offset, offset + keys.length);
        requireThat(block.length === keys.length && !boundaries.some(end => offset < end && end < offset + keys.length),
          "Recursive group crosses a declaration boundary");
        block.forEach((d, i) => {
          tuple(d, decl.length);
          const [key, guards] = tuple(keys[i], 2);
          requireThat(d[0] === kind && d[1] === key && Array.isArray(guards), "Wrong recursive member");
          assert.deepEqual(d.at(-1), keys, "Inconsistent recursive group");
        });
        const deps = checker.functions(block, proof);
        block.forEach((d, i) => {
          deps[i].delete(d[1]);
          checked.push({ kind, name: d[1], signature: d[2], dependencies: [...deps[i]].sort(), assumptions: [] });
        });
        offset += block.length;
      } else {
        checker.declare(decl);
        checker.references.delete(name);
        const signature = kind === "theorem" || kind === "def" ? decl[2] : decl.slice(2);
        checked.push({ kind, name, signature, dependencies: [...checker.references].sort(), assumptions: [] });
        offset++;
      }
      if (sample) sample.groups.push({ first, count: offset - first, kind, name, ms: performance.now() - begin });
    } catch (error) {
      throw new Error((decl && decl[1]) + ": " + error.message);
    }
  }
  const contracts = sample && performance.now();
  checkContracts(checker, modules, declarations);
  if (executable) checkAdapters(checker, modules);
  if (integers) checkIntegerRanges(checker, modules, certificate.integerRange);
  if (sample) {
    sample.phases = { structureMs: checking - start, derivationsMs: contracts - checking,
      obligationsMs: performance.now() - contracts };
  }
  return checked;
}

function replay(certificate) {
  return audit(certificate).length;
}

// Only the shared replay needs a declaration profile. Recursive groups
// are timed as a unit. No per-theorem estimate is attributed to members.
function observed(certificate, metrics, label) {
  if (!metrics) return audit(certificate);
  const sample = { label, declarations: certificate?.declarations?.length, ok: false };
  metrics.replays.push(sample);
  const start = performance.now();
  try {
    const checked = audit(certificate, label === "inventory" || metrics.kind === "replay" ? sample : null);
    sample.ok = true;
    return checked;
  } finally {
    sample.wallMs = performance.now() - start;
  }
}

function readFiles(options, metrics) {
  const json = options.args[0] === "--report=json";
  const files = options.args.slice(json ? 1 : 0);
  requireThat(files.length, "Usage: node formelm-replay.js [--measure=<file>] [--report=json] certificate.json ...");
  const reports = files.map(file => {
    const raw = fs.readFileSync(file, "utf8");
    const declarations = observed(JSON.parse(raw), metrics, file);
    if (metrics) metrics.replays.at(-1).certificateBytes = Buffer.byteLength(raw);
    if (!json) console.log(file + ": replayed " + declarations.length + " declarations");
    return { file, declarations };
  });
  if (json) console.log(JSON.stringify(reports));
}

if (require.main === module) {
  try {
    const args = process.argv.slice(2);
    if (args.some(arg => /^--measure(-dir)?=/.test(arg) || arg === "--count-work")) {
      const { options, record } = require("./formelm-measure");
      const settings = options(args);
      requireThat(!args.some(arg => arg.startsWith("--measure-dir=")), "Specify --measure=<file> for replay.");
      requireThat(!settings.work, "Search counters are only available during compilation.");
      record("replay", settings, metrics => readFiles(settings, metrics));
    } else {
      readFiles({ args });
    }
  } catch (error) {
    console.error("Proof replay failed. " + error.message);
    process.exitCode = 1;
  }
}

module.exports = { replay, audit, observed, digest, preludeSize, legacySize, embedded, standard, sourceEntries, linearHash,
  replace, substitute };
