module
public import FormalProof4FHE.HasteBoots.NativeGoldAccumulatorShiftFold
@[expose] public section

namespace FormalProof4FHE.HasteBoots.NativeGoldAccumulatorCyclicMismatch
open NativeGoldAccumulatorShiftFold (shiftedTable nextRow residual)
open NativeGoldAccumulatorCorrection (correctionTable)
open NativeGoldAccumulatorEndpointValues (halfTable halfWords)
open NativeGoldAccumulatorArithmeticMiss (Flat)
open NativeGoldKeySwitchMeaning (address)
open NativeFieldRepresentation (goldValue)
open NativeFields (Goldilocks)
open ConstructedGoldPbsBlindSplit (poly)
noncomputable section

def ciphertext (ep : NativeLookupRequestWire.Row) (half : Bool) (i : Fin 1024) :=
  goldValue (ep.val.getD (address 1024 half i) 0)

def cell (row : ℕ) (half : Bool) (i : Fin 1024) :=
  (1024*(if half then 1 else 0)+row)*256+i.val/4

def lane (i : Fin 1024) : Fin 4 := ⟨i.val%4,Nat.mod_lt _ (by decide)⟩

theorem poly_word (s : Flat) (row : ℕ) (half : Bool) (i : Fin 1024) :
    poly s row half i = s (cell row half i) (lane i) := by
  unfold poly NativeGoldNttLinkEvents.block cell lane
  simp only [dite_eq_left (by decide : 0 < 4),show 2^10 = 1024 by decide]
  congr 2 <;> omega

theorem shift_word (s : Flat) (row : ℕ) (small : row < 1024) (half : Bool) (i : Fin 1024) :
    shiftedTable s (cell row half i) (lane i) = poly s ((row+1)%1024) half i := by
  rw [poly_word]
  unfold shiftedTable nextRow cell
  have bound := i.isLt
  congr 1
  omega

theorem correction_word (r row : ℕ) (small : row < 1024) (ep : NativeLookupRequestWire.Row) (half : Bool) (i : Fin 1024) :
    correctionTable r ep (cell row half i) (lane i) = if row = r then ciphertext ep half i else 0 := by
  have smallI := i.isLt
  let h : ℕ := if half then 1 else 0
  have div : cell row half i/256 = 1024*h+row := by dsimp [cell,h]; omega
  have rem : cell row half i%256 = i.val/4 := by dsimp [cell,h]; omega
  rw [correctionTable,div,rem,show (1024*h+row)%1024 = row by omega,show (1024*h+row)/1024 = h by omega]
  split
  · unfold halfTable halfWords lane ciphertext
    rw [show i.val/4*4+i.val%4 = i.val by omega,List.getElem?_take_of_lt smallI,List.getElem?_drop,
      List.getD_eq_getElem?_getD]
    cases half <;> simp [address,h]
  · rfl

/-- A violated ciphertext linkage at any padded row gives a nonzero cell
in the 19-variable table actually compressed by the verifier. -/
theorem nonzero (input output : Flat) (initial final : NativeLookupRequestWire.Row) (wrap last row : ℕ)
    (small : row < 1024) (wrong : poly input ((row+1)%1024)-poly output row ≠
      (if row = wrap then ciphertext initial else 0)-(if row = last then ciphertext final else 0)) :
    ∃ j < 2^19, residual input output initial final wrap last j ≠ 0 := by
  by_contra! zero
  apply wrong
  funext half i
  have bound : cell row half i < 2^19 := by have hi := i.isLt; cases half <;> dsimp [cell] <;> omega
  have eq := congrFun (zero _ bound) (lane i)
  change (shiftedTable input (cell row half i) (lane i) - output (cell row half i) (lane i)) -
    (correctionTable wrap initial (cell row half i) (lane i) - correctionTable last final (cell row half i) (lane i)) = 0 at eq
  rw [shift_word input row small,←poly_word output row half i,correction_word wrap row small,correction_word last row small] at eq
  have h := sub_eq_zero.mp eq
  split at h <;> split at h <;> simp_all only [ite_true,ite_false,Pi.sub_apply,Pi.zero_apply]

open NativeGoldTailSource (fold)
open NativeGoldNttCompressionRounds (polynomial)
open NativeGoldAccumulatorProgram
open NativeGoldAccumulatorChallengeBinding (At)

def boundResidual (shape : NativeGoldAccumulatorWire.Shape) (initial final : NativeLookupRequestWire.Row) (sources : List Flat) :=
  residual (sources.getD 0 0) (sources.getD 3 0) initial final (shape.paddedRounds.val-1) (shape.rounds.val-1)

def roundTest (index : ℕ) (shape : NativeGoldAccumulatorWire.Shape) (initial final : NativeLookupRequestWire.Row)
    (sources : List Flat) (previous : List NativeGoldCoefficientsQuery.Pair) :=
  polynomial (NativePackedInterpolation.nodes NativeFields.goldilocksModulus (by decide : 2*4 ≤ NativeFields.goldilocksModulus))
    (19-index-1) (fold 4 previous (boundResidual shape initial final sources))

/-- A missed cyclic equation at any padded row supplies four roots of the
degree-seven polynomial reconstructed from the native binding and prefix. -/
theorem roots {M : Type} (ctx : Context) (choose : NativeGoldBatchPcsProgram.Scheduler M)
    (memory : M) (world : InputIndexedOracle.World) (work : Prepared) (progress : NativeGoldNttRelationOpenings.Progress M)
    (verified : (OracleProgram.run (program ctx choose memory) world).run.1 = .verification work (.done progress))
    (width : work.queries.bound.first.parameters.width.val = 4) (arity : work.queries.bound.first.parameters.numVariables.val = 19)
    (framed : NativeTranscriptFraming.Framed ctx.parent) (smallN : ctx.shape.polynomialSize.val ≤ 1024)
    (bundle : ClassicalGoldRoleBundle.Bundle) (dummy : NativeRootMessage.Digest) (history : List NativeTranscript.Observation) :
    let sources := work.queries.bound.keys.val.map fun key => ConstructedGoldPbsBlindSplit.table bundle dummy history key 4
    let delta := boundResidual ctx.shape ctx.initial ctx.final sources
    (∃ row < 1024, poly (sources.getD 0 0) ((row+1)%1024)-poly (sources.getD 3 0) row ≠
      (if row = ctx.shape.paddedRounds.val-1 then ciphertext ctx.initial else 0)-
      (if row = ctx.shape.rounds.val-1 then ciphertext ctx.final else 0)) →
    fold 4 work.queries.compression.pairs delta 0 = 0 →
    ∃ (i : Fin 19) (a : At M i.val), a.ctx = ctx ∧ a.choose = choose ∧ a.memory = memory ∧ a.world = world ∧
      let p := a.difference (NativeGoldAccumulatorOwnerCut.readTables bundle dummy (roundTest i.val)) history
      p ≠ 0 ∧ p.natDegree ≤ 7 ∧ ∀ lane : Fin 4,
        p.eval ((a.entry.1.state.values[lane.val]?.getD 0 : ℕ) : Goldilocks) = 0 := by
  intro sources delta wrong zero
  obtain ⟨row,small,bad⟩ := wrong
  have len := (initialized ctx choose memory world work progress verified).draws.trans arity
  have nz := nonzero _ _ _ _ _ _ row small bad
  obtain ⟨index,entry,found,_,miss⟩ := NativeGoldAccumulatorChallengeLayout.missed_table_roots
    ctx choose memory world work _ verified width delta (by simpa only [delta,boundResidual,List.length_map,len] using nz) zero
  let a : At M index := ⟨ctx,choose,memory,world,work,.done progress,verified,framed,smallN,width,entry,found⟩
  have inside := (List.getElem?_eq_some_iff.mp found).1
  rw [len] at inside
  refine ⟨⟨index,inside⟩,a,rfl,rfl,rfl,rfl,?_⟩
  simpa only [a,At.difference,At.previous,NativeGoldAccumulatorOwnerCut.readTables,roundTest,
    List.map_take,List.length_map,len] using miss


end
end FormalProof4FHE.HasteBoots.NativeGoldAccumulatorCyclicMismatch
