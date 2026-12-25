import Lean.Replay
import Lean.Util.FoldConsts
open Lean
unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  Lean.withImportModules #[{module := `FormalProof4FHE.TFHE.PBSPostLowOrder},
      {module := `FormalProof4FHE.TFHE.PBSSelfNandCycle},
      {module := `FormalProof4FHE.TFHE.PBSFringeWideCheck},
      {module := `FormalProof4FHE.TFHE.PBSBlockCDF},
      {module := `FormalProof4FHE.TFHE.PBSReuseCircuit},
      {module := `FormalProof4FHE.TFHE.PBSBooleanDAG},
      {module := `FormalProof4FHE.TFHE.PBSDagEstimate}] {} fun env => do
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
    for n in [`FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History.Circuit.OrderMixWeighted.fixed_weighted,
            `FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History.Circuit.BlockCDF.direct_compare,
            `FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History.Circuit.BlockCDF.min_cdf_product,
            `FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History.Circuit.BlockCDF.letterChar_norm_sq,
            `FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History.Circuit.BlockCDF.directL1_full19_eliminated,
            `FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History.Circuit.Reuse.stock_le,
            `FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History.Circuit.Reuse.compact_le,
            `FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History.Circuit.Reuse.joint40_42,
            `FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History.Circuit.Reuse.perGate40_range,
            `FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History.Circuit.Reuse.program_joint40_42,
            `FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History.Circuit.Reuse.program_perGate40,
            `FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History.Circuit.FringeWide.verifyCone,
            `FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History.Circuit.BooleanDAG.lowerRev_sound,
            `FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History.Circuit.BooleanDAG.certified_wide,
            `FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History.Circuit.BooleanDAG.certified_cone,
            `FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History.Circuit.BooleanDAG.certified_reuse_joint42,
            `FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History.Circuit.BooleanDAG.certified_reuse_perGate,
            `FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History.Circuit.FringeWide.per82,
            `FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History.Circuit.FringeWide.per84,
            `FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History.Circuit.FringeWide.per85,
            `FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History.Circuit.FringeWide.per86,
            `FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History.Circuit.FringeWide.joint77,
            `FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History.Circuit.FringeWide.joint78,
            `FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History.Circuit.FringeWide.arbitrary,
            `FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History.Circuit.FringeWide.joint,
            `FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History.Circuit.FringeWide.verify,
            `FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History.Circuit.FringeWide.certified,
            `FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History.Circuit.FringeWide.preserved,
            `FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History.Circuit.FringeWide.cone_cover_per77,
            `FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History.Circuit.PostLow.certified,
            `FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History.Circuit.PostLow.probability,
            `FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History.Circuit.PostLow.improves,
            `FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History.Circuit.PostLow.unpaid_not_grid5,
            `FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History.Circuit.PostLow.unpaid_not_grid4,
            `FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History.Circuit.PostLow.unpaid_not_grid2_of_not_grid1,
            `FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History.Circuit.PostLow.strictly_finer5,
            `FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History.Circuit.PostLow.strictly_finer4,
            `FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History.Circuit.PostLow.batch,
            `FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History.Circuit.PostLow.grid1_empty,
            `FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History.Circuit.PostRank.certified,
            `FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History.Circuit.PostRank.probability,
            `FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History.Circuit.PostRank.improves_openRisk,
            `FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History.Circuit.PostRank.all10,
            `FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History.Circuit.PostRank.all19,
            `FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History.Circuit.PostRank.top_order_medium,
            `FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History.Circuit.PostRank.top_order_long,
            `FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History.Circuit.QuarterMix.levelSeven_all10,
            `FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History.Circuit.QuarterMix.levelSeven_all19,
            `FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History.Circuit.QuarterMix.frontier10,
            `FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History.Circuit.QuarterMix.frontier19,
            `FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History.Circuit.LevelSeven.certified,
            `FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History.Circuit.LevelSeven.improves,
            `FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History.Circuit.LevelSeven.probability,
            `FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History.Circuit.LevelSeven.unpaid_not_grid7,
            `FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History.Circuit.LevelSeven.strictly_finer,
            `FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History.Circuit.LevelSeven.eight,
            `FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History.Circuit.LevelSeven.all,
            `FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History.Circuit.LevelSeven.exact_eval3,
            `FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History.Circuit.SelfNandCycle.no_failure_of_repeat,
            `FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History.Circuit.OrderBand.certified,
            `FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History.Circuit.OrderBand.improves,
            `FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History.Circuit.OrderBand.probability,
            `FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History.Circuit.OrderBand.escape,
            `FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History.Circuit.OrderBand.any_list,
            `FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History.Circuit.OrderBand.frontier,
            `FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History.Circuit.OrderBand.seven,
            `FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History.Circuit.OrderMix.layers,
            `FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History.Circuit.OrderMix.fixed,
            `FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History.Circuit.LevelSix.certified,
            `FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History.Circuit.LevelSix.probability,
            `FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History.Circuit.LevelSix.improves,
            `FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History.Circuit.TwoWeights.arbitrary,
            `FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History.Circuit.TwoWeights.improves,
            `FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History.Circuit.MixedCount.mixed,
            `FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History.Circuit.MixedCount.exact_value,
            `FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History.Circuit.MixedCount.fixed,
            `FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History.Circuit.Taper.per82,
            `FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History.Circuit.Ramp.per84,
            `FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History.Circuit.Taper.interruption,
            `FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History.Circuit.Taper.certified,
            `FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History.Circuit.Taper.joint76,
            `FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History.Circuit.Taper.per86,
            `FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History.Circuit.Ramp.joint78,
            `FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History.Circuit.Accept.self,
            `FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History.Circuit.Accept.prefix_ok,
            `FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History.Circuit.Screen.mixed,
            `FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History.Circuit.Screen.exact_test,
            `FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History.Circuit.Arc.certified,
            `FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History.Circuit.Arc.improves,
            `FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History.Circuit.RelationBands.arbitrary,
            `FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History.Circuit.ParityWalk.certified,
            `FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History.Circuit.Rotor.fixed,
            `FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History.Circuit.ShuffleSum.bound] do
      unless (checked.find? n).isSome do throw <| IO.userError s!"unchecked {n}"
    IO.println "Fresh kernel replay of the certificate dependency closure passed"
    (← IO.getStdout).flush
