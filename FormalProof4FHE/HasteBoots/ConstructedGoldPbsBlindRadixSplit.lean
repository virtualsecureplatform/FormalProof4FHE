module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsDigitWork
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsBlindRadixSplit
open OracleProgram (run)
open ConstructedGoldPbsBlindSplit (Tables poly WrongCoefficientDigits)
open ConstructedGoldPbsRadixSplit (entry)
open NativeFields (Goldilocks goldilocksModulus)
open NativeBlindRotation (digit)
noncomputable section

/-- The three linear relations at one position: reconstruction of the input
from the digits in radix 256, and both borrow endpoints zero. -/
def Reconstructed (input : ℕ → Fin 4 → Goldilocks) (digits : Fin 8 → ℕ → Fin 4 → Goldilocks)
    (borrows : Fin 9 → ℕ → Fin 4 → Goldilocks) (position : ℕ) : Prop :=
  entry input position = ∑ i : Fin 8, (256 : Goldilocks)^i.val * entry (digits i) position ∧
    entry (borrows 0) position = 0 ∧ entry (borrows (Fin.last 8)) position = 0

/-- The comparison lookup of limb `limb` at one position. -/
def Member (digits : Fin 8 → ℕ → Fin 4 → Goldilocks) (borrows : Fin 9 → ℕ → Fin 4 → Goldilocks)
    (limb : Fin 8) (position : ℕ) : Prop :=
  ![entry (digits limb) position,entry (borrows limb.castSucc) position,entry (borrows limb.succ) position] ∈
    RadixCanonicity.table goldilocksModulus 256 (RadixCanonicity.modulusDigit goldilocksModulus 256 limb.val)

/-- The 18 registry slots at one position, in the order input, digits, borrows. -/
def slots (input : ℕ → Fin 4 → Goldilocks) (digits : Fin 8 → ℕ → Fin 4 → Goldilocks)
    (borrows : Fin 9 → ℕ → Fin 4 → Goldilocks) (position : ℕ) :
    Fin (2*8+2) → MatrixFold.Cube 0 → Fin 1 → Goldilocks :=
  fun factor _ _ =>
    if factor.val = 0 then entry input position
    else if small : factor.val ≤ 8 then entry (digits ⟨factor.val-1,by omega⟩) position
    else entry (borrows ⟨factor.val-9,by have := factor.isLt; omega⟩) position

theorem slots_digit (input : ℕ → Fin 4 → Goldilocks) (digits : Fin 8 → ℕ → Fin 4 → Goldilocks)
    (borrows : Fin 9 → ℕ → Fin 4 → Goldilocks) (position : ℕ) (i : Fin 8) (cell : MatrixFold.Cube 0) (lane : Fin 1) :
    slots input digits borrows position (DecompositionLinear.digit i) cell lane = entry (digits i) position := by
  have bound := i.isLt
  unfold slots DecompositionLinear.digit
  rw [ite_eq_right (by simp),dite_eq_left (by change i.val+1 ≤ 8; omega)]
  rfl

theorem slots_borrow (input : ℕ → Fin 4 → Goldilocks) (digits : Fin 8 → ℕ → Fin 4 → Goldilocks)
    (borrows : Fin 9 → ℕ → Fin 4 → Goldilocks) (position : ℕ) (i : Fin 9) (cell : MatrixFold.Cube 0) (lane : Fin 1) :
    slots input digits borrows position (DecompositionLinear.borrow i) cell lane = entry (borrows i) position := by
  unfold slots DecompositionLinear.borrow
  rw [ite_eq_right (by simp),dite_eq_right (by change ¬8+1+i.val ≤ 8; omega)]
  congr 2
  apply Fin.ext
  change 8+1+i.val-9 = i.val
  omega

/-- Integer content at one position: each digit is the radix-256 digit of the
canonical representative of the input. -/
theorem digit_entry (input : ℕ → Fin 4 → Goldilocks) (digits : Fin 8 → ℕ → Fin 4 → Goldilocks)
    (borrows : Fin 9 → ℕ → Fin 4 → Goldilocks) (position : ℕ)
    (linear : Reconstructed input digits borrows position) (lookup : ∀ limb, Member digits borrows limb position)
    (i : Fin 8) :
    (entry (digits i) position).val = (entry input position).val/256^i.val%256 := by
  have valid : DecompositionLinear.Relation ((256 : ℕ) : Goldilocks) (slots input digits borrows position) := by
    intro cell lane
    refine ⟨?_,?_,?_⟩
    · simp only [slots_digit]
      rw [Nat.cast_ofNat]
      exact linear.1
    · exact (slots_borrow input digits borrows position _ cell lane).trans linear.2.1
    · exact (slots_borrow input digits borrows position _ cell lane).trans linear.2.2
  let cell : MatrixFold.Cube 0 := ()
  have member : RadixCanonicity.LookupAt goldilocksModulus 256 (slots input digits borrows position) cell 0 := by
    intro limb
    rw [slots_digit,slots_borrow,slots_borrow]
    exact lookup limb
  have result := RadixCanonicity.digits_of_constraints (p := goldilocksModulus) (radix := 256) (d := 8) (by decide)
    (by decide +kernel) (by decide +kernel) (slots input digits borrows position) valid cell 0 member i
  rw [slots_digit] at result
  exact result

theorem split (source : Tables) (borrows : Bool → Fin 9 → ℕ → Fin 4 → Goldilocks)
    (wrong : WrongCoefficientDigits source) :
    (∃ half position, position < 2^21 ∧ ¬Reconstructed (source.radix half) (source.digit half) (borrows half) position) ∨
      ∃ half position, position < 2^21 ∧ ∃ limb, ¬Member (source.digit half) (borrows half) limb position := by
  by_contra! all
  obtain ⟨round,half,level,copy,bad⟩ := wrong
  apply bad
  funext index
  let row := round.val+2^10*(if copy then 1 else 0)
  let position := row*2^10+index.val
  have inside : position < 2^21 := by
    have r := round.isLt
    have i := index.isLt
    dsimp [position,row]
    cases copy <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> omega
  have coords (flat : ℕ → Fin 4 → Goldilocks) : poly flat round.val copy index = entry flat position := by
    rfl
  have correct := digit_entry (source.radix half) (source.digit half) (borrows half) position
    (all.1 half position inside) (all.2 half position inside) level
  rw [←coords,←coords] at correct
  unfold digit
  rw [←ZMod.natCast_zmod_val (poly (source.digit half level) round.val copy index),correct]
  rfl

/-- A failed digit identity selects one of the two completed radix calls. The
borrow words come from that call's own proof roots. -/
theorem accepted_split {M : Type} (ctx : ConstructedGoldClassicalStandardEntry.Context M)
    (memory : M) (world : InputIndexedOracle.World) (prior : ConstructedGoldClassicalKeySwitchEntry.Prefix M)
    (reached : NativeGoldKeySwitchProgram.Reached M) (result : NativeGoldKeySwitchExtraction.Outcome M)
    (computed : (run (ConstructedGoldClassicalStandardEntry.program ctx memory) world).run.1 = .verification prior (.verification reached result))
    (dummy : NativeRootMessage.Digest) (history : List NativeTranscript.Observation)
    (wrong : WrongCoefficientDigits (ConstructedGoldPbsBlindSplit.tables dummy world history ctx)) :
    let input := ConstructedGoldClassicalRadixEntry.loopInput (ConstructedGoldClassicalStandardEntry.original ctx).monomial.accumulator.radix
    let source := ConstructedGoldPbsBlindSplit.tables dummy world history ctx
    ∃ (half : Bool) (r : NativeGoldPbsRadixLoop.Receipt M), r ∈ prior.prior.radix.receipts ∧
      r.call.half = (if half then 1 else 0) ∧ NativeGoldPbsRadixLoop.Checked input ctx.single ctx.batch world r ∧
      ∃ position < 2^21,
      let borrows := fun i : Fin 9 => ConstructedGoldPbsBlindSplit.rootTable ctx.bundle dummy world history r.call.proof.borrowRoots.val i.val
      (¬Reconstructed (source.radix half) (source.digit half) borrows position) ∨
        ∃ i, ¬Member (source.digit half) borrows i position := by
  intro input source
  let orig := ConstructedGoldClassicalStandardEntry.original ctx
  have key := ConstructedGoldClassicalKeySwitchEntry.program_origin orig memory world prior _ computed
  have mono := ConstructedGoldClassicalMonomialEntry.program_origin orig.monomial memory world prior.prior prior.context _ key.1
  have acc := ConstructedGoldClassicalAccumulatorEntry.program_origin orig.monomial.accumulator memory world prior.prior.prior
    prior.prior.shape prior.prior.ntt prior.prior.radix prior.prior.built _ mono.1
  have ready := ConstructedGoldClassicalRadixEntry.initialized orig.monomial.accumulator.radix memory world prior.prior.prior
    prior.prior.shape prior.prior.ntt prior.prior.radix acc.1
  have sides (half : Bool) : ∃ r ∈ prior.prior.radix.receipts, r.call.half = (if half then 1 else 0) := by
    apply (List.mem_map (f := fun r : NativeGoldPbsRadixLoop.Receipt M => r.call.half)).mp
    rw [ready.2.1]
    cases half <;> simp
  choose receipt mem tag using sides
  let borrows := fun h (i : Fin 9) => ConstructedGoldPbsBlindSplit.rootTable ctx.bundle dummy world history (receipt h).call.proof.borrowRoots.val i.val
  rcases split source borrows wrong with ⟨h,pos,inside,linear⟩ | ⟨h,pos,inside,lookup⟩
  · exact ⟨h,receipt h,mem h,tag h,ready.2.2.2.2 _ (mem h),pos,inside,Or.inl linear⟩
  · exact ⟨h,receipt h,mem h,tag h,ready.2.2.2.2 _ (mem h),pos,inside,Or.inr lookup⟩

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsBlindRadixSplit
