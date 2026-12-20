import Lean.Replay
import Lean.Util.FoldConsts
open Lean
unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  Lean.withImportModules #[{module := `FormalProof4FHE.TFHE.PBSFringeRange}] {} fun env => do
    let mut todo := #[`Quot, `Eq]
    for (n, _) in env.constants.map₁ do
      if [`FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History].any (·.isPrefixOf n) then
        todo := todo.push n
    let roots := todo
    let mut out : Std.HashMap Name ConstantInfo := {}
    while !todo.isEmpty do
      let n := todo.back!
      todo := todo.pop
      if out.contains n then continue
      let some c := env.constants.map₁[n]? | throw <| IO.userError s!"missing {n}"
      out := out.insert n c
      for k in c.getUsedConstantsAsSet do todo := todo.push k
      if let .inductInfo i := c then
        for k in i.all do todo := todo.push k
    IO.println s!"{roots.size} roots, {out.size} declarations"
    (← IO.getStdout).flush
    let checked ← (← mkEmptyEnvironment).toKernelEnv.replay out
    for n in [`FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History.Circuit.Fringe.certified,
            `FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History.Circuit.Fringe.arbitrary,
            `FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History.Circuit.Fringe.joint,
            `FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History.Circuit.Fringe.preserved,
            `FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History.Circuit.Fringe.per86,
            `FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History.Circuit.Fringe.gate84,
            `FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History.Circuit.Fringe.total] do
      unless (checked.find? n).isSome do throw <| IO.userError s!"unchecked {n}"
    IO.println "Fresh kernel replay of the certificate dependency closure passed"
    (← IO.getStdout).flush
