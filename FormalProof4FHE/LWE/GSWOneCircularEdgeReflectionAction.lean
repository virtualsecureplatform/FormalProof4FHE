import FormalProof4FHE.LWE.GSWOneCircularShiftSecretSecurity

/-! # Public reflections of the genuine signed table -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.EdgeReflection
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FreeSet (aux)
open IntervalTriangle (Table signals)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open PairSyndrome (offset hint cut endpoints)
open SignedError (act signs symmetric)
open SingleHint (uniform answer read)

open FormalProof4FHE.BlockBinary
open Tangent.Clique.Direct.Reorder.Block.Fixed Extrapolate GSWQuadraticPreimage

open Tangent.Clique.Direct.Flip.Original (size size_eq)

open SingleHint (decode)
open UnaryHint (outside)

/-! ## A public reflection on the genuine signed table -/

section
variable (k : ℕ)
local notation "I" => Fin (aux k)
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "Ks" => Bits (aux k)
local notation "Rows" => Bits (Nat.choose (aux k) 2)
local notation "Tr" => Table k
local notation "Test" => Table k → ProbComp Bool
local notation "ideal" => ($ᵗ Table k)
local notation "g" => PairSyndrome.halfStep k
local notation "zeroes" => (fun _ : Fin (Nat.choose (aux k) 2) ↦ false)
local notation "fixed" s:arg => FirstParity.given (symmetric (narrow (FreeSet.index k)))
  (IntervalOrdinary.correction k) s

def reflect (a : Rows) : Equiv.Perm (Tr) := (decode k a).symm.trans (decode k zeroes)

theorem undo (a : Rows) (X : Tr) : reflect k a (decode k a X) = decode k zeroes X :=
  congrArg (decode k zeroes) ((decode k a).symm_apply_apply X)

theorem decoded (a : Rows) (Y : Tr) :
    decode k a Y = SignedError.change a Y + offset k a := rfl

theorem mask (a : Rows) (X : Tr) (i : I) (c : Col) :
    (reflect k a X).1 i c =
      if a c then 2*endpoints k i c - X.1 i c else X.1 i c := by
  obtain ⟨Y,rfl⟩ := (decode k a).surjective X
  rw [undo]
  simp only [decoded,
    SignedError.change,SignedError.columns,Matrix.of_apply,offset,Prod.fst_add,Matrix.add_apply]
  rcases Bool.eq_false_or_eq_true (a c) with h|h <;> simp [h,act]
  ring

theorem body (a : Rows) (X : Tr) (c : Col) :
    (reflect k a X).2 c = if a c then g - X.2 c else X.2 c := by
  obtain ⟨Y,rfl⟩ := (decode k a).surjective X
  rw [undo]
  simp only [decoded,
    SignedError.change,signs,offset,Prod.snd_add,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    binaryEmbed]
  rcases Bool.eq_false_or_eq_true (a c) with h|h <;> simp [h,act]

theorem zero (X : Tr) : reflect k zeroes X = X := (decode k zeroes).apply_symm_apply X

theorem action (a b : Rows) (X : Tr) :
    reflect k a (reflect k b X) = reflect k (Parity.combine a b) X := by
  refine Prod.ext (Matrix.ext fun i c ↦ ?_) (funext fun c ↦ ?_)
  · simp only [mask,Parity.combine]
    rcases Bool.eq_false_or_eq_true (a c) with h|h <;>
    rcases Bool.eq_false_or_eq_true (b c) with t|t <;> simp [h,t]
  simp only [body,Parity.combine]
  rcases Bool.eq_false_or_eq_true (a c) with h|h <;>
    rcases Bool.eq_false_or_eq_true (b c) with t|t <;> simp [h,t]

theorem uniform (a : Rows) (F : Test) :
    score ideal (F ∘ reflect k a) = score ideal F := by
  simp only [score,PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card]
  exact Fintype.expect_equiv (reflect k a) _ _ fun _ ↦ rfl

theorem law (s : Ks) (a : Rows) (F : Test) :
    score (fixed s) (F ∘ reflect k a) = answer k s (hint k s a) (read k F zeroes) := by
  have hh : hint k s (hint k s a) = a := UnaryHint.cancel k (cut k) s a
  rw [← SingleHint.exact k (F ∘ reflect k a) s (hint k s a),hh]
  simp only [SingleHint.read,Function.comp_def,undo]

end

/-! ## Bounding the conditional score after reflecting disjoint groups of pairs -/

section
variable (k : ℕ)
local notation "Ks" => Bits (aux k)
local notation "Test" => Table k → ProbComp Bool
local notation "ideal" => ($ᵗ Table k)
local notation "regular" => OuterLWE.Secure FreeSet.index FreeSet.aux
local notation "sym" => symmetric (narrow (FreeSet.index k))
local notation "quad" => PackedTriangle.source (symmetric (narrow (FreeSet.index k)))
  (IntervalOrdinary.correction k)
local notation "origin" => (fun _ : Fin (aux k) ↦ false)
local notation "zeroes" => (fun _ : Fin (Nat.choose (aux k) 2) ↦ false)
local notation "fixed" s:arg => FirstParity.given (symmetric (narrow (FreeSet.index k)))
  (IntervalOrdinary.correction k) s

variable (U : Finset (Fin (aux k))) (a : Bits (Nat.choose (aux k) 2))
local notation "signsAt" x:arg => ShiftSecret.stars k U a x zeroes

noncomputable def profile (F : Test) (s : Ks) (x : Ks) :=
  score (fixed s) (F ∘ reflect k (signsAt x)) - score ideal F

noncomputable def mass (F : Test) := 𝔼 s, 𝔼 x, |profile k U a F s x|

theorem start (F : Test) (s : Ks) : profile k U a F s origin = score (fixed s) F - score ideal F := by
  have he : signsAt origin = zeroes := by
    funext c
    simp [ShiftSecret.stars,ShiftSecret.coin]
  simp only [profile,he,Function.comp_def,zero]

theorem law_mean (F : Test) : mass k U a F =
    𝔼 x, ShiftSecret.deviation k (signsAt x) (read k F zeroes) := by
  have he : score ideal (read k F zeroes) = score ideal F := SignedError.uniform _ _ _
  rw [mass,Finset.expect_comm]
  simp only [ShiftSecret.deviation,he,profile,law]

theorem bound (F : Test) :
    SignedError.error k sym F ≤ 𝔼 s, |profile k U a F s origin| := by
  simp only [SignedError.error,FirstParity.marginal,start]
  conv_lhs => rw [← Finset.expect_const (ι := Ks) Finset.univ_nonempty (score ideal F),
    ← Finset.expect_sub_distrib]
  exact Finset.abs_expect_le _ _

theorem average (F : Test) :
    (𝔼 s, 𝔼 x, profile k U a F s x) =
      (𝔼 x, score quad (F ∘ reflect k (signsAt x))) - score ideal F := by
  rw [Finset.expect_comm]
  simp only [profile,FirstParity.marginal,Finset.expect_sub_distrib,
    Finset.expect_const Finset.univ_nonempty]

end

section
local notation "regular" => OuterLWE.Secure FreeSet.index FreeSet.aux

open Tangent.Clique.Direct.Flip.Original (size size_eq)
local notation "Test" i:arg => Table i → ProbComp Bool

theorem secure (D : ℕ → ℕ) (hl : OuterLWE.Secure FreeSet.index D) (P : Polynomial ℕ) :
    ∃ δ : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (δ i)) ∧
      ∀ i v, ∀ (e : Fin (D i) ⊕ Fin v ≃ Fin (aux i)) a,
      ∀ F : Test i, Mixture (signals i) F (P.eval i) →
        mass i (outside i e) a F ≤ δ i := by
  obtain ⟨δ,hn,hc⟩ := ShiftSecret.spread D hl (FirstMask.budget P)
  refine ⟨δ,hn,fun i v e a F hf ↦ ?_⟩
  rw [law_mean]
  exact hc i v e a _ _ (SingleHint.build i P hf _)

theorem ordinary (hl : regular) (P : Polynomial ℕ) :
    ∃ δ : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (δ i)) ∧
      ∀ i a, ∀ F : Test i, Mixture (signals i) F (P.eval i) →
        mass i ∅ a F ≤ δ i := by
  obtain ⟨δ,hn,hc⟩ := ShiftSecret.full_block hl (FirstMask.budget P)
  refine ⟨δ,hn,fun i a F hf ↦ ?_⟩
  rw [law_mean]
  exact hc i a _ _ (SingleHint.build i P hf _)

end

end FormalProof4FHE.LWE.GSWOneCircular.EdgeReflection
