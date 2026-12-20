import Lean.Replay
import Lean.Util.FoldConsts
open Lean
unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  Lean.withImportModules #[{module := `FormalProof4FHE.TFHE.PBSLogLimitStock}] {} fun env => do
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
    for n in [`FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History.Circuit.SliceCell.count,
            `FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History.Circuit.Transcript.charge,
            `FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History.Circuit.ColumnLaw.upper,
            `FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History.Circuit.Logged.arbitrary,
            `FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History.Circuit.LogLimit.incompatible,
            `FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History.Circuit.SliceCell.endpoint,
            `FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History.Circuit.SliceCell.width,
            `FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History.Circuit.ColumnLaw.affine,
            `FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History.Circuit.Logged.stock42,
            `FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History.Circuit.Logged.stock44,
            `FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History.Circuit.Logged.stock48,
            `FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History.Circuit.LogLimit.overlap] do
      unless (checked.find? n).isSome do throw <| IO.userError s!"unchecked {n}"
    IO.println "Fresh kernel replay of the certificate dependency closure passed"
    (← IO.getStdout).flush
