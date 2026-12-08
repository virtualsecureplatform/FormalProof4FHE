module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsEndpointRoots
public import FormalProof4FHE.HasteBoots.NativeGoldAccumulatorOwnerCut
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsEndpointFirstRead
open NativeGoldAccumulatorEndpointValues
open NativeGoldAccumulatorArithmeticMiss (Flat)
open NativeGoldAccumulatorChallengeBinding (At)
open NativeGoldAccumulatorOwnerCut (readTables)
open NativeFields (Goldilocks goldilocksModulus)
open NativeGoldCoefficientsQuery (Pair)
open NativeGoldNttRelationSampling (Draw)
open NativeGoldTailSource (fold step)
open NativeGoldNttCompressionRounds (polynomial)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

def boundSource (sources : List Flat) (finalSide : Bool) := sources.getD (if finalSide then 3 else 0) 0
def boundRow (shape : NativeGoldAccumulatorWire.Shape) (finalSide : Bool) := if finalSide then shape.rounds.val-1 else 0
def endpoint (initial final : NativeLookupRequestWire.Row) (finalSide : Bool) := if finalSide then final else initial

/-- The challenge prefix fixes all inputs to the endpoint test. For the
last draw its ten intervening row matrices are discarded. -/
def roundTest (finalSide : Bool) (shape : NativeGoldAccumulatorWire.Shape)
    (initial final : NativeLookupRequestWire.Row) (sources : List Flat) (previous : List Pair) :=
  let selectedPrefix := previous.take 8
  let delta := rowSlice (boundSource sources finalSide) (boundRow shape finalSide) -
    publicSlice (endpoint initial final finalSide)
  polynomial (NativePackedInterpolation.nodes goldilocksModulus (by decide : 2*4 ≤ goldilocksModulus))
    (8-selectedPrefix.length) (fold 4 selectedPrefix delta)

/-- A missed endpoint yields the first-read reader's four-root event at an
actual compression round of the accumulator. -/
theorem round_miss {M : Type} (ctx : NativeGoldAccumulatorProgram.Context)
    (choose : NativeGoldBatchPcsProgram.Scheduler M) (memory : M) (world : World)
    (work : NativeGoldAccumulatorProgram.Prepared) (result : NativeGoldNttRelationOpenings.Result M)
    (verified : (run (NativeGoldAccumulatorProgram.program ctx choose memory) world).run.1 = .verification work result)
    (framed : NativeTranscriptFraming.Framed ctx.parent) (small : ctx.shape.polynomialSize.val ≤ 1024)
    (width : work.queries.bound.first.parameters.width.val = 4)
    (front middle : List (Draw × Pair)) (last : Draw × Pair)
    (layout : work.queries.compression.entries = front ++ middle ++ [last]) (size : front.length = 8)
    (rows : middle.length = 10) (bundle : ClassicalGoldRoleBundle.Bundle) (dummy : NativeRootMessage.Digest)
    (history : List NativeTranscript.Observation) (finalSide : Bool) :
    let sources := work.queries.bound.keys.val.map fun key => ConstructedGoldPbsBlindSplit.table bundle dummy history key 4
    let source := boundSource sources finalSide
    let row := boundRow ctx.shape finalSide
    let target := endpoint ctx.initial ctx.final finalSide
    ConstructedGoldPbsBlindSplit.poly source row ≠ (fun half i =>
      NativeFieldRepresentation.goldValue (target.val.getD (NativeGoldKeySwitchMeaning.address 1024 half i) 0)) →
    step 4 last.2 (fun half => fold 4 (front.map Prod.snd) source (1024*half+row)) 0 =
      endpointFold target (work.queries.compression.entries.map Prod.snd) last.2 →
    ∃ (j : ℕ) (a : At M j), (j < 8 ∨ j = 18) ∧ a.world = world ∧ a.ctx = ctx ∧
      a.choose = choose ∧ a.memory = memory ∧
      let poly := a.difference (readTables bundle dummy (roundTest finalSide)) history
      poly ≠ 0 ∧ poly.natDegree ≤ 7 ∧ ∀ lane : Fin 4,
        poly.eval ((a.entry.1.state.values[lane.val]?.getD 0 : ℕ) : Goldilocks) = 0 := by
  intro sources source row target different equal
  obtain ⟨i,entry,found,_,miss⟩ := ConstructedGoldPbsEndpointRoots.observed_roots ctx choose memory world
    work result verified width front middle last layout size source row target different equal
  obtain ⟨j,atJ,selectedPrefix,location⟩ := ConstructedGoldPbsEndpointRoots.prefix_location front middle last entry i found
  let a : At M j := ⟨ctx,choose,memory,world,work,result,verified,framed,small,width,entry,layout ▸ atJ⟩
  have range : j < 8 ∨ j = 18 := by rcases location with ⟨rfl,h⟩ | ⟨h,_⟩ <;> omega
  refine ⟨j,a,range,rfl,rfl,rfl,rfl,?_⟩
  have mapped : ((a.previous.map Prod.snd).take 8) = (((front++[last]).map Prod.snd).take i) := by
    simp only [← List.map_take]
    apply congrArg (List.map Prod.snd)
    simpa only [a,At.previous,layout,size] using selectedPrefix
  have ilt := (List.getElem?_eq_some_iff.mp found).1
  have len : ((front++[last]).map Prod.snd).length = 9 := by simp [size]
  have short : (((front++[last]).map Prod.snd).take i).length = i := by
    apply List.length_take_of_le
    simpa only [List.length_map] using ilt.le
  dsimp only [At.difference,readTables,roundTest]
  change (let p := polynomial _ (8-((a.previous.map Prod.snd).take 8).length)
            (fold 4 ((a.previous.map Prod.snd).take 8) (rowSlice source row-publicSlice target))
          p ≠ 0 ∧ p.natDegree ≤ 7 ∧ ∀ lane : Fin 4,
            p.eval ((entry.1.state.values[lane.val]?.getD 0 : ℕ) : Goldilocks) = 0)
  rw [mapped,short]
  simpa only [len,show 9-i-1 = 8-i by omega] using miss

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsEndpointFirstRead
