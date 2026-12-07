import DTL

open Lean

def main : IO Unit := do
  let env ← importModules #[{ module := `DTL }] {} (loadExts := true)
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  let mut previous : Option (String × Elab.IncrementalState) := none
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let request ← IO.ofExcept do
      let json ← Json.parse line
      let document ← json.getObjValAs? (Option String) "document"
      let source ← json.getObjValAs? String "source"
      pure (document, source)
    let (document, source) := request
    let input := Parser.mkInputContext source "Document.lean"
    let (_, parser, headerMessages) ← Parser.parseHeader input
    -- Reuse only the last document's snapshots. Completion probes use no document key.
    let old := previous.bind fun (key, state) => if document == some key then some state else none
    let command := Elab.Command.mkState env headerMessages {}
    let state ← Elab.IO.processCommandsIncrementally input parser command old
    if let some key := document then
      previous := some (key, state)
    let messages := state.commandState.messages
    let output ← messages.toList.mapM fun msg => msg.toString
    let response := Json.mkObj [("output", toJson (String.join output)),
      ("status", toJson (if messages.hasErrors then 1 else 0 : Nat))]
    stdout.putStrLn response.compress
    stdout.flush
