import Lean.Replay
import Lean.Util.FoldConsts
open Lean
unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  Lean.withImportModules #[{module := `FormalProof4FHE.TFHE.PBSSparseLimit}] {} fun env => do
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
    for n in [`FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History.Circuit.Sparse.stock72,
            `FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History.Circuit.Sparse.upper,
            `FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History.Circuit.Sparse.price550,
            `FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History.Circuit.Sparse.price470,
            `FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History.Circuit.Sparse.all72,
            `FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History.Circuit.Sparse.certified,
            `FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History.Circuit.Sparse.incompatible,
            `FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History.Circuit.Chord.stock48,
            `FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History.Circuit.Screen.exact_test] do
      unless (checked.find? n).isSome do throw <| IO.userError s!"unchecked {n}"
    IO.println "Fresh kernel replay of the certificate dependency closure passed"
    (← IO.getStdout).flush
