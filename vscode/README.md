# DTL for VS Code

The extension highlights `.dt` files and starts the DTL language server for hover,
completion, go-to-definition and diagnostics. It checks unsaved documents in
isolation.

Install the `.vsix` using **Extensions: Install from VSIX…**. Install the DTL
checker and its pinned Lean toolchain, then set **DTL: Server Path** to the
absolute path to the repository's `dt` executable. Open a `.dt` file to start
the language server. The **DTL** output channel shows server startup errors.
