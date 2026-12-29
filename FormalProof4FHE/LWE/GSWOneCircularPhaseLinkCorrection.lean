import FormalProof4FHE.LWE.GSWOneCircularAssociatedSecurity
import FormalProof4FHE.LWE.GSWOneCircularNativePublicSwitch

/-! # The correction phase at a fixed first key -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.PhaseLink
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
open Recycle (rows encode)
open TableSeed (charge table Masks Errors Bounded)
open NativeTriangle (move)
open PrecisionGates (twoWidths twoWidths_fits)

open TableShift (phase)
open SplitSeed (judge Matches distance)

/-! ## Vanishing correction phases for exact ordinary inputs -/

section

variable {q p u v h l n d o : ℕ} [NeZero q] [NeZero p] [NeZero u] [NeZero v] [NeZero h] [NeZero l]
variable (e : Fin d ⊕ Fin o ≃ Fin n) (g : GSWGadget.Parameters q) (pub a : ℕ)
local notation "M" => errorCount g n pub
local notation "Body" => Fin (d.choose 2) → ZMod p
local notation "Tri" => BatchTranscript (ZMod p) d (d.choose 2)
local notation "Funs" => BatchTranscript (ZMod q) d (errorCount g n pub) → ProbComp Bool
local notation "K" => Core.compiler e a g pub
local notation "W" => UniformInterval.sample q

local notation "part" => NativeTriangle.correction e g pub a l

open Core (pad cut builder)
open Product (value amplify)
local notation "AType" => Recycle.Table (Recycle.Vec q d) (d.choose 2)

omit [NeZero q] in
theorem lookup (s : Bits d) (A : AType) (i j : Fin n) (hij : i ≠ j) :
    value (binaryEmbed (pad e s)) (builder e (encode (binaryEmbed s) A 0) 0 i j) = 0 := by
  obtain ⟨u,rfl⟩ := e.surjective i
  obtain ⟨v,rfl⟩ := e.surjective j
  cases u <;> cases v
  case inl.inl u v =>
    have huv : u ≠ v := by intro h; subst v; exact hij rfl
    simp only [Core.builder,Equiv.symm_apply_apply,Core.raised]
    simp only [Triangle.read,dite_eq_left huv,
      encode,Recycle.batch,Product.value,add_zero,vecMul,dotProduct,mul_neg,Finset.sum_neg_distrib]
    abel
  all_goals simp [Core.builder,Product.value]

theorem zero (s : Bits d) (A : AType) (c : Fin M) :
    value (binaryEmbed (pad e s))
      (Core.term e (encode (binaryEmbed s) A 0) a g pub c) = 0 := by
  unfold Core.term Product.term
  unfold errorCount at c
  refine Fin.addCases (fun _ ↦ ?_) (fun i ↦ ?_) c
  · simp [Product.value]
  simp only [Fin.addCases_right,Product.control]
  cases h : (fullLayout g n).coordinate i with
  | none => simp [Product.value]
  | some j =>
    by_cases hj : j = encryptedIndex g i
    · simp [hj,Product.value]
    simp only [ite_eq_right hj]
    have he := lookup e s A _ _ (Ne.symm hj)
    unfold amplify
    split
    · simp [Product.value]
    unfold Product.value at he
    simp only [Product.value,dotProduct_smul,smul_eq_mul,← mul_add,he,mul_zero]

theorem vanish (s : Bits d) (A : AType) :
    Reduction.residual K 0 (s,encode (binaryEmbed s) A 0,0) = 0 := by
  funext i
  have hc := zero e g pub a s A i
  simp only [Core.pad_eq,Product.value] at hc
  rw [← Core.dot_cut] at hc
  simpa only [Reduction.residual,Pi.add_apply,Pi.sub_apply,Pi.zero_apply,zero_add,
    Core.compiler,vecMul,cut,sub_zero] using! hc

theorem erase (hl : q = l*p) (R t : ℕ) (F : Funs) (s : Bits d) (Z : Tri) :
    score (Tangent.Twin.fixed (W R t) M s) (move F (part Z)) =
      score (Tangent.Twin.fixed (W R t) M s) (move F (part (0,phase s Z))) := by
  let U : Tri := (0,phase s Z)
  let X := encode (binaryEmbed s) (rows.symm Z.1) (0 : Body)
  have hd : Z = X + U := by
    simp only [X,U,TableShift.phase,encode,Recycle.batch,Equiv.apply_symm_apply,Prod.mk_add_mk,add_zero]
    simp
  have he : move F (part Z) = move (move F (part U)) (part X) := by
    conv_lhs => rw [hd,TableShift.correction_add e g pub a hl]
    funext Y
    simp [move,add_assoc]
  rw [he]
  have hx := NativeTriangle.raise_real hl s (rows.symm Z.1) (0 : Body)
  change NativeTriangle.raiseBatch q l X = _ at hx
  have hz : HelperEntropy.high hl ∘ (0 : Body) = 0 := by funext i; simp
  rw [hz] at hx
  have hc := NativeTriangle.compiled K 0 R t (move F (part U)) s (NativeTriangle.raiseBatch q l X)
  rw [hx,vanish] at hc
  rw [SplitSeed.fixed e g pub R t (move F (part (0,phase s Z)))]
  unfold NativeTriangle.correction
  rw [hx]
  exact hc

end

/-! ## A mismatch in any one bit makes the relative phase uniform -/

section

variable {p d : ℕ} [NeZero p]
local notation "M" => Matrix (Fin d) (Fin (Nat.choose d 2)) (ZMod p)
local notation "BitsD" => Bits d
local notation "Mask" => Recycle.Table (Recycle.Vec p d) (Nat.choose d 2)
local notation "Body" => Fin (Nat.choose d 2) → ZMod p

omit [NeZero p] in
theorem row (s t : BitsD) (i : Fin d) (hi : s i ≠ t i) (A : Mask) (f v : Body) :
    phase s (encode (binaryEmbed t)
      (A + rows.symm (NativePublic.rowMask i (if t i then v else -v))) f) =
      phase s (encode (binaryEmbed t) A f) + v := by
  have he (U : M) : rows (A + rows.symm U) = rows A + U := by ext; rfl
  simp only [TableShift.phase,encode,Recycle.batch,he,vecMul_add,NativePublic.row_phase]
  cases hs : s i <;> cases ht : t i <;> simp [hs,ht] at hi ⊢ <;> abel

theorem wrong (s t : BitsD) (hne : s ≠ t) (f : Body) (F : Body → ℝ) :
    (𝔼 A : Mask, F (phase s (encode (binaryEmbed t) A f))) = 𝔼 v, F v := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  let G := fun A : Mask ↦ phase s (encode (binaryEmbed t) A f)
  have hh (v : Body) : (𝔼 A, F (G A + v)) = 𝔼 A, F (G A) :=
    Fintype.expect_equiv (Equiv.addRight
      (rows.symm (NativePublic.rowMask i (if t i then v else -v)))) _ _
      (fun A ↦ congrArg F (row s t i hi A f v).symm)
  calc
    _ = 𝔼 v, 𝔼 A, F (G A + v) := by
      simp only [hh,Finset.expect_const Finset.univ_nonempty,G]
    _ = 𝔼 A, 𝔼 v, F (G A + v) := Finset.expect_comm _ _ _
    _ = _ := by
      have ht (A) : (𝔼 v, F (G A + v)) = 𝔼 v, F v :=
        Fintype.expect_equiv (Equiv.addLeft (G A)) _ _ fun _ ↦ rfl
      simp only [ht,Finset.expect_const Finset.univ_nonempty]

end

/-! ## A comparison using only the correction phase at the first secret -/

section

variable (m : DimFamily) (k : ℕ)
local notation "a" => cutoff k
local notation "B" => narrowPrecision (atRoot k)
local notation "g" => native k
local notation "pub" => publicSamples k
local notation "rad" => wideRadius k
local notation "retry" => retries k
local notation "offer" => ViewObserver k
local notation "ok" => atRoot k ≤ k
local notation "Tr" => NativeTriangle.Table m k
local notation "Keys" => Bits (m.len k)
local notation "E" => NativeTriangle.split m k
local notation "reduce" => Restriction.reduce (NativeTriangle.split m k) (native k) (publicSamples k)

local notation "l" => HelperEntropy.padding k
local notation "Mask" => Recycle.Table (Recycle.Vec (modulus (atRoot k)) (m.len k)) (Nat.choose (m.len k) 2)
local notation "Body" => Fin (Nat.choose (m.len k) 2) → ZMod (modulus (atRoot k))
local notation "rand" => SparseFlip.randomize k
local notation "pad" => Core.pad (NativeTriangle.split m k)
local notation "ideal" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "loss" => Reduction.loss (errorCount (native k) (dimension k) (publicSamples k))

local notation "jury" => TableShift.jury m k
local notation "pen" D:arg Z:arg x:arg =>
  SparseBlank.error k (TableShift.jury m k D Z) (Core.pad (NativeTriangle.split m k) x)

local notation "observeAt" D:arg x:arg Z:arg =>
  observe k (TableShift.jury m k D Z) (Core.pad (NativeTriangle.split m k) x) (blank k)

noncomputable def center (D : offer) (s : Keys) (v₀ : Body) :=
  observeAt D s (0,v₀)

noncomputable def discrepancy (D : offer) (s : Keys) (v₀ : Body) :=
  |center m k D s v₀ - score ideal D|

theorem normalize (hk : ok) (D : offer) (A : Mask) (s : Keys) (f : Body)
    (hf : Bounded m k f) (Z : Tr) :
    |SplitSeed.value m k D (table m k A s f false) Z -
      center m k D s (phase s Z)| ≤ charge m k A := by
  have hb := SplitSeed.base E g pub a («l» := l) (split_low k hk) (split_large k hk)
    rad retry B (reduce (rand D)) A s f hf Z
  rw [erase E g pub a (modulus_split k hk),SplitSeed.fixed E g pub,TableShift.jury_score] at hb
  simp only [SplitSeed.value,judge,TableSeed.table,TableSeed.entry,
    Bool.false_eq_true,ite_false,add_zero]
  exact hb.trans (le_add_of_nonneg_right (by unfold Reduction.loss; positivity))

theorem canonical (hk : ok) (D : offer) (s : Keys) (Z : Tr) :
    discrepancy m k D s (phase s Z) = pen D Z s := by
  have h := erase E g pub a (modulus_split k hk) rad retry (reduce (rand D)) s Z
  rw [SplitSeed.fixed E g pub,SplitSeed.fixed E g pub,
    TableShift.jury_score,TableShift.jury_score] at h
  rw [discrepancy,center,← h,SparseBlank.error,TableShift.fair_jury]

theorem transport (hk : ok) (D : offer) (A : Mask) (s : Keys) (f : Body)
    (hf : Bounded m k f) (Z : Tr) :
    |SplitSeed.value m k D (table m k A s f false) Z - score ideal D| ≤
      charge m k A + discrepancy m k D s (phase s Z) :=
  (abs_sub_le _ _ _).trans (add_le_add (normalize m k hk D A s f hf Z) le_rfl)

end

end FormalProof4FHE.LWE.GSWOneCircular.PhaseLink
