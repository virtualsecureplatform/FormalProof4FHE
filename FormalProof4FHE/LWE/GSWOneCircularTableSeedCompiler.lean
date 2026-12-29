import FormalProof4FHE.LWE.GSWOneCircularTriangleBitSecurity

/-! # The cost of the low digits at a fixed input to the compiler -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.TableSeed
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
open Extrapolate (score)
open TFHE.NoiseBounds
open Mini.Remix (atRoot smaller)
open NativeTriangle (DimFamily split_low split_large bits_fit scale_power scales)
open HelperEntropy (modulus_split)
open Recycle (mix encode rows pack)
open NativeTriangle (low test move down)
open NativeResize (liftTest loadBatch ready)
open LeftoverHash (binarySubsetSum)

/-! ## The conditional cost of reusing one low table -/

section

variable {G : Type} [Fintype G] [DecidableEq G] [AddCommGroup G] [SampleableType G]
variable {r m : ℕ}
local notation "Seed" => Recycle.Table G r
local notation "Out" => Recycle.Table G m
local notation "Tape" => Recycle.Coins r m

noncomputable def penalty (m : ℕ) (A : Seed) :=
  tvDist (Recycle.mix A <$> ($ᵗ Recycle.Coins r m)) ($ᵗ Recycle.Table G m)

omit [Fintype G] [DecidableEq G] in
theorem nonneg (A : Seed) : 0 ≤ penalty m A := tvDist_nonneg _ _

theorem average :
    (𝔼 A : Seed, penalty m A) ≤ Recycle.cost r m (Fintype.card G) := by
  have h := SeededProductTV.leftover_hash_columns
    (binarySubsetSum (D := Fin r) (G := G))
    LeftoverHash.binarySubsetSum_isTwoUniversal m
  have he : evalDist (SeededProductTV.hashedColumns
      (binarySubsetSum (D := Fin r) (G := G)) m) =
      evalDist (SeededProductTV.joint ($ᵗ Seed) fun A ↦ mix A <$> ($ᵗ Tape)) := by
    rw [SeededProductTV.evalDist_hashedColumns_eq_uniform_tape]
    simp only [SeededProductTV.joint,map_eq_bind_pure_comp,Function.comp_def,
      bind_assoc]
    rfl
  unfold tvDist at h
  rw [he,SeededProductTV.evalDist_idealColumns_eq_uniform_tape,← tvDist,
    SeededProductTV.tvDist_joint_eq_average] at h
  rw [Fintype.expect_eq_sum_div_card,← SquaredBias.expectation_uniform_eq_sum_div]
  simpa only [expectation,penalty,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,
    Nat.cast_pow,Nat.cast_ofNat,Recycle.cost,Recycle.Coins,Recycle.Table] using! h

omit [DecidableEq G] in
theorem reuse (A : Seed) (F : Out → ProbComp Bool) :
    |(𝔼 c : Tape, Pr[= true | F (mix A c)].toReal) -
      𝔼 Y, Pr[= true | F Y].toReal| ≤ penalty m A := by
  have ht := (abs_probOutput_toReal_sub_le_tvDist _ _).trans
    (tvDist_bind_right_le F (mix A <$> ($ᵗ Tape)) ($ᵗ Out))
  simpa only [penalty,map_eq_bind_pure_comp,Function.comp_def,bind_assoc,LawfulMonad.pure_bind,
    PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card] using! ht

end

/-! ## Mask and augmented seed costs before expanding a table -/

section

variable {q u v p h n m r : ℕ} [NeZero q] [NeZero u] [NeZero v] [NeZero p] [NeZero h]
local notation "Q" => ZMod q
local notation "Raw" => BatchTranscript (ZMod q) n m
local notation "Source" => BatchTranscript (ZMod p) n r
local notation "Base" => BatchTranscript (ZMod v) n r
local notation "Vec" => Recycle.Vec v n
local notation "Col" => Recycle.Col v n
local notation "SmallMask" => Recycle.Table (Recycle.Vec v n) r
local notation "InputMask" => Recycle.Table (Recycle.Vec p n) r
local notation "InputBody" => Fin r → ZMod p
local notation "mag" => LatticeCrypto.centeredRepr
local notation "Reader" => BatchTranscript (ZMod q) n m → ProbComp Bool
local notation "Shift" => BatchTranscript (ZMod p) n r → BatchTranscript (ZMod q) n m
local notation "W" => UniformInterval.sample q

def digits (v : ℕ) (A : InputMask) : Recycle.Table (Recycle.Vec v n) r :=
  fun i j ↦ ((A i j).val : ZMod v)

noncomputable def realCost (v m : ℕ) [NeZero v] (A : InputMask) :=
  penalty m (digits v A)

noncomputable def fairCost (v m : ℕ) [NeZero v] (X : Source) :=
  penalty m (pack.symm (down v X))

theorem mask_mean (hp : p = v*h) :
    (𝔼 A : InputMask, realCost v m A) ≤ Recycle.cost r m (Fintype.card Vec) := by
  rw [NativeTriangle.split_masks hp]
  refine Finset.expect_le Finset.univ_nonempty fun X _ ↦ ?_
  have he (L : SmallMask) : digits v (NativeTriangle.place p L X) = L := by
    have hx := NativeTriangle.down_real hp (fun _ ↦ false) L X 0
    exact congrArg (fun Y : Base ↦ rows.symm Y.1) hx
  simp only [realCost,he]
  exact average

theorem table_mean (hp : p = v*h) :
    (𝔼 X : Source, fairCost v m X) ≤ Recycle.cost r m (Fintype.card Col) := by
  rw [NativeTriangle.split_table hp]
  refine Finset.expect_le Finset.univ_nonempty fun Y _ ↦ ?_
  simp only [fairCost,NativeTriangle.down_merge hp]
  rw [Fintype.expect_equiv pack.symm _ (fun A ↦ penalty m A) (fun _ ↦ rfl)]
  exact average

omit [NeZero p] in
theorem fair (hq : q = u*v) (χ : ProbComp Q) (Z : Shift) (F : Reader) (X : Source) :
    |Pr[= true | test u v χ Z F X].toReal - score ($ᵗ Raw) F| ≤ fairCost v m X := by
  let K := fun (Y : Recycle.Table Col m) ↦ loadBatch u χ (move F (Z X)) (pack Y)
  have hi : (𝔼 Y, Pr[= true | K Y].toReal) = score ($ᵗ Raw) F := by
    rw [← NativeTriangle.move_uniform F (Z X),← NativeResize.lift_fair hq χ]
    exact Fintype.expect_equiv pack _ _ fun _ ↦ rfl
  have hh := reuse (pack.symm (down v X)) K
  rw [hi] at hh
  simp only [K,Recycle.pack_mix,Equiv.apply_symm_apply] at hh
  simp only [test,liftTest,PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card]
  exact hh

omit [NeZero v] [NeZero h] in
theorem descend (hp : p = v*h) (s : Bits n) (A : InputMask) (f : InputBody) :
    down v (encode (binaryEmbed s) A f) =
      encode (binaryEmbed s) (digits v A) (low hp ∘ f) := by
  have he (i j) : low hp ((rows A) i j) = rows (digits v A) i j :=
    NativeTriangle.low_apply hp _
  apply Prod.ext
  · rfl
  funext j
  simp only [down,encode,Recycle.batch,Pi.add_apply,← NativeTriangle.low_apply hp,map_add,
    vecMul,dotProduct,map_sum,map_mul,he,Function.comp_apply]
  simp [binaryEmbed]

omit [NeZero h] in
theorem real (hp : p = v*h) (hq : q = u*v) (R t : ℕ) (Z : Shift) (F : Reader)
    (s : Bits n) (A : InputMask) (f : InputBody) (B : ℕ)
    (hf : ∀ j, (mag (low hp (f j))).natAbs ≤ B) :
    |Pr[= true | test u v (W R t) Z F (encode (binaryEmbed s) A f)].toReal -
      score (Tangent.Twin.fixed (W R t) m s) (move F (Z (encode (binaryEmbed s) A f)))| ≤
      Reduction.loss m R t (NativeResize.movement n r u B) + realCost v m A := by
  let T := move F (Z (encode (binaryEmbed s) A f))
  have hh := reuse (digits v A) (ready (v := v) u (W R t) T s)
  rw [NativeResize.lifted_mask hq] at hh
  refine (abs_sub_le _ _ _).trans (add_le_add ?_ hh)
  rw [test,descend hp,liftTest]
  simp only [PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card]
  exact NativeBias.uniform_average _ _
    (NativeResize.compare_at hq R t T s (digits v A) (low hp ∘ f) B hf)

end

/-! ## One common mask estimate for all secrets, errors and tests -/

section

variable {q p u v h l n d o : ℕ} [NeZero q] [NeZero p] [NeZero u] [NeZero v] [NeZero h] [NeZero l]
variable (e : Fin d ⊕ Fin o ≃ Fin n) (g : GSWGadget.Parameters q) (pub a : ℕ)
local notation "M" => errorCount g n pub
local notation "N" => d.choose 2
local notation "Mask" => Recycle.Table (Recycle.Vec p d) (d.choose 2)
local notation "Body" => Fin (d.choose 2) → ZMod p
local notation "Tri" => BatchTranscript (ZMod p) d (d.choose 2)
local notation "Funs" => BatchTranscript (ZMod q) d (errorCount g n pub) → ProbComp Bool
local notation "K" => Core.compiler e a g pub
local notation "G" => Restriction.internal e g pub
local notation "loss" => Reduction.loss (errorCount g n pub)
local notation "W" => UniformInterval.sample q
local notation "mag" => LatticeCrypto.centeredRepr

def entry (b : ℕ) (A : Mask) (s : Bits d) (f : Body) (flag : Bool) : Tri :=
  encode (binaryEmbed s) A (f + if flag then Triangle.signal b s else 0)

omit [NeZero h] in
theorem point (hp : p = v*h) (hq : q = u*v) (hl : q = l*p) {b : ℕ}
    (ha : 2^a = l*2^b) (hb : v ∣ 2^b) (hg : g.base = 2)
    (R t B : ℕ) (hs : ∀ j : Fin g.levels, 2 ^ (j.val - a) * (l*B) ≤ 2^a)
    (F : Funs) (A : Mask) (s : Bits d) (f : Body) (hf : ∀ i, (mag (f i)).natAbs ≤ B)
    (flag : Bool) :
    |Pr[= true | test u v (W R t) (NativeTriangle.correction e g pub a l) F (entry b A s f flag)].toReal -
      score (BareTriangle.output e g pub R t s flag) F| ≤
      (loss R t (NativeResize.movement d N u B) + realCost v M A) + loss R t (2^a) := by
  have he (i : Fin N) :
      (mag (low hp ((f + if flag then Triangle.signal (q := p) b s else 0) i))).natAbs ≤ B := by
    cases flag
    · simp only [Bool.false_eq_true,ite_false,add_zero]
      exact (NativeTriangle.low_small hp _).trans (hf i)
    simp only [ite_true,Pi.add_apply,map_add,NativeTriangle.low_signal hp s hb,add_zero]
    exact (NativeTriangle.low_small hp _).trans (hf i)
  refine (abs_sub_le _ _ _).trans (add_le_add
    (real hp hq R t (NativeTriangle.correction e g pub a l) F s A _ B he) ?_)
  unfold NativeTriangle.correction BareTriangle.output
  cases flag
  · simp only [Bool.false_eq_true,ite_false,add_zero,NativeTriangle.raise_real hl]
    refine NativeTriangle.compiled_bound K 0 R t F s _ (2^a) ?_
    exact BareTriangle.ordinary_bound e g pub a _ _ _ hs (fun i ↦
      (HelperEntropy.high_bound hl _).trans (Nat.mul_le_mul_left _ (hf i)))
  simp only [ite_true,NativeTriangle.raise_source hl s ha]
  refine NativeTriangle.compiled_bound K G R t F s _ (2^a) ?_
  apply Core.compile_bound _ _ _ _ _ _ _ _ hg hs
  exact fun i ↦ (HelperEntropy.high_bound hl _).trans (Nat.mul_le_mul_left _ (hf i))

end

end FormalProof4FHE.LWE.GSWOneCircular.TableSeed
