import Lean

/-!
Check ServiceProof.lean in a single environment, releasing syntax and editor
snapshots between complete groups. The same file can be checked with the
ordinary Lean frontend. The separate audit imports the serialized module.
-/

open Lean Elab

private def diagnostics (messages : MessageLog) : IO Unit := do
  for msg in messages.toList do
    IO.eprint (← msg.toString)
  if messages.hasErrors || messages.toList.any (·.severity == .warning) then
    throw (IO.userError "service proof failed")

private def newlines (text : String) : Nat :=
  text.foldl (fun n c => if c == '\n' then n + 1 else n) 0

private def checkPiece (input : Parser.InputContext) (start : Parser.ModuleParserState)
    (state : Command.State) : IO Command.State := do
  let checked ← Elab.IO.processCommands input start state
  diagnostics checked.commandState.messages
  unless input.atEnd checked.parserState.pos do
    throw (IO.userError "service proof stopped before the end of a group")
  return { checked.commandState with messages := {}, infoState := {}, snapshotTasks := #[] }

-- Initializers are needed by imported tactics, as in the command-line
-- frontend. Only this driver imports Lean. The proof uses its own header.
unsafe def main (args : List String) : IO Unit := do
  let [source, target] := args | throw (IO.userError "expected source and output paths")
  initSearchPath (← findSysroot)
  enableInitializersExecution
  -- The driver is only used with new output paths. A failed check must
  -- never leave a previous result available to the dependency audit.
  if ← System.FilePath.pathExists target then
    throw (IO.userError s!"output already exists: {target}")
  let opts := (Options.empty.setBool `warningAsError true).setBool `Elab.async false
  let pieces := (← IO.FS.readFile source).splitOn "\n-- v13 service proof boundary\n"
  let first :: rest := pieces | throw (IO.userError "empty service proof")
  let input := Parser.mkInputContext first source
  let (header, start, messages) ← Parser.parseHeader input
  let (env, messages) ← processHeader header opts messages input (mainModule := `ServiceProof)
  diagnostics messages
  let mut state ← checkPiece input start (Command.mkState env {} opts)
  let mut lines := newlines first + 2
  for part in rest do
    IO.eprintln s!"Checking {source} from line {lines + 1}"
    let chunk := Parser.mkInputContext (String.ofList (List.replicate lines '\n') ++ part) source
    state ← checkPiece chunk {} state
    lines := lines + newlines part + 2
  writeModule state.env target
