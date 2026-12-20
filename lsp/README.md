# basalt-lsp

A language server for Basalt files: LSP over stdin/stdout
(`Content-Length` framing, UTF-16 positions).

```sh
cargo install --path lsp    # or: cargo build --release -p basalt-lsp
```

## Features

| Feature | LSP method |
| --- | --- |
| Parse and elaboration errors, `#check`/`#reduce` output (as information) | `textDocument/publishDiagnostics` |
| Type of the constant, binder or local under the cursor, with its docstring | `textDocument/hover` |
| Tactic state under the cursor inside a `by` block (when not on an identifier) | `textDocument/hover` |
| Goals before/after the tactic at the cursor | `$/basalt/goals` (custom request) |
| Go to definition of constants defined in the file or the Prelude | `textDocument/definition` |
| Outline of declarations (namespaces, constructors, fields) | `textDocument/documentSymbol` |

Each version of a document is elaborated on a worker thread after a quiet
period (`debounceMs`); results for outdated versions are dropped, and
requests about a version still being elaborated are answered when it
finishes. Full and ranged `didChange` updates are both accepted.

### The Prelude

Unlike `basalt`, the server has no built-in standard library: documents
are elaborated on top of a `stdlib/Prelude.lean` file, elaborated once and
cached (reloaded when it changes on disk). It is found, in order, from:

1. `initializationOptions.preludePath` (relative paths are resolved
   against the workspace root);
2. the `BASALT_PRELUDE` environment variable;
3. the nearest `stdlib/Prelude.lean` in a parent directory of the document.

Otherwise documents are elaborated without a Prelude. Opening the Prelude
itself elaborates it on its own.

### Initialization options

```json
{ "preludePath": "stdlib/Prelude.lean", "debounceMs": 200 }
```

### `$/basalt/goals`

Params: `TextDocumentPositionParams`. Result: `null` outside tactic
blocks, otherwise

```jsonc
{
  "rendered": "h : p ∧ q\n⊢ q ∧ p",   // the goals at the cursor, as text
  "goals": [Goal],                     // the state at the cursor
  "goalsBefore": [Goal],               // before the tactic
  "goalsAfter": [Goal],                // after the tactic
  "tactic": "constructor",             // or null at the start of a block
  "range": Range,                      // the tactic's range, or null
  "error": null                        // the tactic's error, if it failed
}
// Goal:
{ "tag": "succ", "hypotheses": [{ "names": ["a", "b"], "type": "Nat", "value": null }],
  "target": "a + b = b + a", "rendered": "case succ\na b : Nat\n⊢ a + b = b + a" }
```

With the cursor on a tactic, `goals` is the state after it (before it
when the cursor is at its very start); between tactics, the state after
the previous one; right after `by`, the initial goal.

## VS Code

There is no dedicated extension; use a generic LSP client such as
*Generic LSP Client* (`zsol.vscode-glspc`). In `settings.json`:

```jsonc
{
  "files.associations": { "*.lean": "lean" },
  "glspc.serverPath": "/abs/path/to/basalt/target/release/basalt-lsp",
  "glspc.languageId": "lean",
  "glspc.initializationOptions": {
    "preludePath": "/abs/path/to/basalt/stdlib/Prelude.lean"
  }
}
```

Disable the Lean 4 extension in this workspace, since it claims `*.lean`
files too. The goal view shows as hover inside `by` blocks; the custom
`$/basalt/goals` request needs client-side code.

## Neovim (0.10+)

```lua
vim.filetype.add({ extension = { lean = "lean" } })

vim.api.nvim_create_autocmd("FileType", {
  pattern = "lean",
  callback = function(args)
    vim.lsp.start({
      name = "basalt-lsp",
      cmd = { "/abs/path/to/basalt/target/release/basalt-lsp" },
      root_dir = vim.fs.root(args.buf, { "stdlib", ".git" }),
      init_options = { preludePath = "stdlib/Prelude.lean" },
    })
  end,
})

-- :BasaltGoals shows the tactic state at the cursor in a floating window.
vim.api.nvim_create_user_command("BasaltGoals", function()
  local params = vim.lsp.util.make_position_params(0, "utf-16")
  vim.lsp.buf_request(0, "$/basalt/goals", params, function(err, result)
    if err or not result then
      vim.notify(err and err.message or "no goals here")
      return
    end
    vim.lsp.util.open_floating_preview(vim.split(result.rendered, "\n"), "lean", { border = "rounded" })
  end)
end, {})
```

Hover, go-to-definition, document symbols and diagnostics work with the
default LSP setup.

## Known gaps

* Elaboration is not cancellable: an edit during a long elaboration waits
  for it to finish.
* No hover on the binding occurrences of `let`, `have`, `match`-pattern
  names and tactic-introduced hypotheses (their uses have one).
* Go-to-definition covers global constants, not locals. No references,
  rename, completion or semantic tokens.
* Goal states are recorded per tactic, not per `rw` rule or `simp` step.
