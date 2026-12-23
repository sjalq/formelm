use zed_extension_api as zed;

struct FormElmExtension;

impl zed::Extension for FormElmExtension {
    fn new() -> Self {
        Self
    }

    fn language_server_command(
        &mut self,
        _language_server_id: &zed::LanguageServerId,
        worktree: &zed::Worktree,
    ) -> zed::Result<zed::Command> {
        let lsp_bin = worktree
            .which("formelm-lsp")
            .unwrap_or_else(|| "/Users/sjalq/git/formelm/zed-formelm/lsp/formelm-lsp.js".to_string());

        let node = worktree.which("node").unwrap_or_else(|| "node".to_string());

        Ok(zed::Command {
            command: node,
            args: vec![lsp_bin],
            env: Default::default(),
        })
    }
}

zed::register_extension!(FormElmExtension);
