# DTL for VS Code

The extension highlights `.dt` files and starts the DTL language server for hover,
completion, go-to-definition and diagnostics. It checks unsaved documents in
isolation.

Install the `.vsix` using **Extensions: Install from VSIX…**. Install the DTL
checker and its pinned Lean 4.19.0 toolchain. On Linux and macOS, set **DTL:
Server Path** to the absolute path to the repository's `dt` script.

On Windows, use the Python launcher with Python 3.10 or newer. Add these settings
to your VS Code user `settings.json`, replacing the script path with your checkout.

```json
{
  "dtl.serverPath": "py.exe",
  "dtl.serverArgs": ["-3", "-X", "utf8", "C:/path/to/dtl/dt"]
}
```

If `py.exe` is unavailable, use the absolute path to `python.exe` for
`dtl.serverPath` and remove `"-3"` from `dtl.serverArgs`. VS Code appends
the `lsp` subcommand. Make sure Lean is on the Windows PATH seen by VS Code
or set `DTL_LEAN` to the absolute path to `lean.exe`.

Reload the VS Code window and open a `.dt` file to start the language server.
The **DTL** output channel shows server startup errors.
