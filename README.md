# DTL

DTL checks single-file dependent type and proof programs in `.dt` files. The
frontend parses source, resolves names in a fresh file environment, and lowers
the result to a controlled Lean elaboration interface. Lean 4 checks the
declarations and the generated recursor applications. The checker audits all
accepted declarations for transitive dependencies on explicit axioms and
`sorry`.

## Check a file

Use Python 3.10 or newer and Lean 4.19.0. With Elan installed, the repository's
`lean-toolchain` selects the version. For a standalone Lean installation, set
`DTL_LEAN` to the absolute path to its `lean` executable.

```sh
./dt check tests/fixtures/logic.dt --types --axioms
./dt check tests/fixtures/recursors.dt
./dt check tests/fixtures/quotients.dt
./dt check usercode.dt
```

The first invocation builds the Lean interface and caches it under
`.dtl-build/`. Set `DTL_CACHE` to put the cache elsewhere. The checker returns a
nonzero exit code if any declaration has a diagnostic. Use `--dump-backend`
when debugging elaboration.

Each `sorry` assumes a value of the type required at that position. You can
use several in the same proof, and the checker still checks every surrounding
expression. Add a type annotation when the checker cannot infer the type.
Declarations that use `sorry` can be referenced later in the file.
`dt check --axioms` reports `sorry` as an assumption for those declarations
and their dependents.

The migrated exercise file keeps all 73 declaration names, both explicit
axioms and the 25 original `sorry` holes. The test suite also checks a copy
with all holes filled, including the classical dependencies.
[usercode.dt](usercode.dt)

The migration preserves `Or.elim`, `False.elim` and `False.summon` as dotted
source names. A dotted declaration must follow its nominal prefix. These names
are ordinary file bindings. A local receiver with the same spelling takes
precedence in a projection.

## Blocks and formatting

File-level and local definitions use `name [: Type] = expression`. A block
can destructure values in local definitions and ends with `-> expression`.
Use `{ -> () }` for a unit-valued block and `{}` for an empty record literal.
An expression-bodied function still uses `=> expression`.

```dtl
Flag: Type = enum { off, on }

flip = (flag: Flag): Flag => {
  result: Flag = match flag {
    .off => .on
    .on => .off
  }
  -> result
}
```

Newlines separate definitions and list items. Semicolons still separate
definitions on one line, and commas separate list items on one line. Write
`(x,)` for a singleton tuple. A line break after an operator that needs a
right operand, such as `=` or `=>`, continues the expression. Indentation
helps locate delimiter errors. Brackets and separators determine grouping.

Run `./dt fmt file.dt` to print formatted source or add `--write` to update
the file. **Format Document** in VS Code uses the same formatter on the
current buffer. Multiline groups use a fixed indent and place the closing
delimiter at the opening line's indent. Formatting preserves comments and
works with unfinished proofs such as `sorry`. A syntax error prevents edits.

## Tests

```sh
python3 -m unittest discover -s tests -v
npm ci --prefix vscode
npm test --prefix vscode
```

The compiler fixtures use source-defined types and reflexivity to test
computation. The LSP tests launch the real server over stdio, exercise unsaved
buffers, and check that document versions and source environments stay isolated.

## VS Code

Use **Extensions: Install from VSIX…** or install the packaged extension from
the command line. [dtl-0.1.0.vsix](dist/dtl-0.1.0.vsix)

```sh
code --install-extension dist/dtl-0.1.0.vsix
```

On Linux and macOS, set **DTL: Server Path** to the absolute path to `dt`.
On Windows, configure the extension to launch `dt` through Python.
[Windows setup](vscode/README.md)

Open a `.dt` file for highlighting, completion, hover, go-to-definition and
diagnostics. The **DTL** output channel shows language-client and launch
errors. The server uses the
same kernel checker as the CLI and checks text in memory. The VSIX includes
the editor client and uses the configured local checker for its server.

Run `npm run package --prefix vscode` after installing the pinned npm
dependencies to rebuild the VSIX. To debug the client, open the `vscode/`
directory in VS Code and run **Run DTL Extension** in the Extension Development
Host. Configure the server in that host and open `usercode.dt`. Inspect local
binding and constructor hovers, jump from `.intro` to its enum declaration, and
edit a proof in an unsaved fixture to see diagnostics appear and clear.

Run the automated extension-host smoke test from the repository root with a VS
Code executable and an available display.

```sh
DTL_SMOKE_DT="$PWD/dt" code \
  --extensionDevelopmentPath="$PWD/vscode" \
  --extensionTestsPath="$PWD/vscode/test/extension-smoke.js"
```

## Limits

- Explicit recursor matches with `with` or supplementary `and` cases require
  one constructor arm per recursor minor premise. Hypotheses accept variables,
  wildcards and type annotations. Ordinary matches use Lean's coverage and
  index refinement. Explicit motives are the route for dependencies that
  ordinary match inference cannot abstract.
- Type display abbreviates internal projections in some inferred dependent
  tuple signatures. A dependent proof field can be projected when its type can
  be expressed with the preceding permitted projections.
- Editor recovery keeps information from successfully parsed and checked
  declarations. In incomplete expressions without a resolved receiver or
  expected type, completion falls back to names known at that position.
