import FormalProof4FHE.LWE.GSWOneCircularControlRequestsMatching

/-! # Read one binary coordinate for each position requested -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ControlRequests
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
open Mini.Remix (atRoot smaller)
open NativeBias (uniform_average iid_average)
open LeftoverHash (binarySubsetSum)
open TFHE.NoiseBounds
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)

open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary

open NativeMoment (Trees Readable reserve)
open BooleanRestriction (Short bitValue)
open Tangent.Clique.Direct

/-! ## Mixtures of decision trees on binary strings -/

section

variable {n t u m : ℕ}
local notation "Idx" => Fin n
local notation "K" => Bits n
local notation "Func" => Bits n → ℝ

theorem fixed (b : Bool) :
    Trees (t+1) (fun _ : K ↦ bitValue b) := by
  exact ⟨Unit,inferInstance,fun _ ↦ 1,fun _ _ ↦ b,fun _ ↦ zero_le_one,by simp,
    fun _ ↦ .leaf t b,fun _ ↦ by simp⟩

theorem mix {J : Type} [Fintype J] (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) (ht : ∑ j, w j = 1)
    (F : J → Func) (h : ∀ j, Trees t (F j)) :
    Trees t (fun s ↦ ∑ j, w j * F j s) := by
  choose I inst p f hp hs hf he using h
  let _ : ∀ j, Fintype (I j) := inst
  refine ⟨Σ j, I j,inferInstance,fun z ↦ w z.1 * p z.1 z.2,fun z ↦ f z.1 z.2,
    fun z ↦ mul_nonneg (hw _) (hp _ _),?_,fun z ↦ hf _ _,fun s ↦ ?_⟩
  · simp only [Fintype.sum_sigma,← Finset.mul_sum,hs,mul_one,ht]
  simp only [Fintype.sum_sigma,mul_assoc,← Finset.mul_sum,← he]

theorem branch (i : Idx) {F G : Func} (h : Trees t F) (h' : Trees t G) :
    Trees (t+1) (fun s ↦ if s i then F s else G s) := by
  obtain ⟨I,inst,p,f,hp,hs,hf,he⟩ := h
  obtain ⟨J,inst',q,g,hq,hu,hg,hd⟩ := h'
  refine ⟨I × J,inferInstance,fun z ↦ p z.1 * q z.2,
    fun z s ↦ if s i then f z.1 s else g z.2 s,
    fun z ↦ mul_nonneg (hp _) (hq _),?_,fun z ↦ .branch i (hf _) (hg _),fun s ↦ ?_⟩
  · simp only [Fintype.sum_prod_type,← Finset.mul_sum,hu,mul_one,hs]
  dsimp only
  cases s i
  · simp only [Bool.false_eq_true,ite_false,hd,Fintype.sum_prod_type,mul_assoc,
      ← Finset.mul_sum,← Finset.sum_mul,hs,one_mul]
  simp only [ite_true,he,Fintype.sum_prod_type,← Finset.sum_mul,← Finset.mul_sum,hu,mul_one]

theorem average (B : Finset Idx) (hB : B.Nonempty) (F : Idx → Func) (h : ∀ j, Trees t (F j)) :
    Trees t (fun s ↦ 𝔼 j ∈ B, F j s) := by
  let w := fun j ↦ if j ∈ B then (B.card:ℝ)⁻¹ else 0
  have hw (j) : 0 ≤ w j := by unfold w; split <;> positivity
  have ht : ∑ j, w j = 1 := by
    have hn : (B.card:ℝ) ≠ 0 := by exact_mod_cast hB.card_pos.ne'
    simp [w,hn]
  convert mix w hw ht F h using 1
  funext s
  simp [w,Finset.expect_eq_sum_div_card,ite_mul,
    ← Finset.mul_sum,div_eq_inv_mul]

end

/-! ## Replace a name request by a query to its message bit -/

section

variable {n t u m : ℕ}
local notation "Perm" => Equiv.Perm (Fin n)
local notation "K" => Bits n
local notation "History" => Finset (Fin n × Fin n)
local notation "Test" => Equiv.Perm (Fin n) → ℝ
local notation "Func" => Bits n → ℝ

/-- The whole collection of named objects is fixed before the tree
is chosen. The unknown permutation maps positions to names. -/
inductive Forward (n : ℕ) : ℕ → (Equiv.Perm (Fin n) → ℝ) → Prop
  | leaf (t : ℕ) (b : Bool) : Forward n t (fun _ ↦ bitValue b)
  | ask {t : ℕ} (i : Fin n) (F : Fin n → Equiv.Perm (Fin n) → ℝ)
      (h : ∀ j, Forward n t (F j)) : Forward n (t+1) (fun π ↦ F (π i) π)
  | coins {J : Type} [Fintype J] {t : ℕ} (p : J → ℝ) (F : J → Equiv.Perm (Fin n) → ℝ)
      (hp : ∀ j, 0 ≤ p j) (hw : ∑ j, p j = 1) (h : ∀ j, Forward n t (F j)) :
      Forward n t (fun π ↦ ∑ j, p j * F j π)

theorem complete (a : K) (H : History) {F : Test} (h : Forward n t F) :
    ∃ G : Func, Trees (t+1) G ∧ ∀ s, (compatible a s H).Nonempty →
      G s = 𝔼 π ∈ compatible a s H, F π := by
  induction h generalizing H with
  | leaf t b =>
    exact ⟨_,fixed b,fun s hs ↦ (Finset.expect_const hs _).symm⟩
  | @ask t i F _ ih =>
    choose G hg he using fun j ↦ ih j (insert (i,j) H)
    let B := choices a H i
    let Q := fun (b : Bool) (s : K) ↦ 𝔼 j ∈ B b, G j s
    have hq (b : Bool) : Trees (t+1) (Q b) := by
      by_cases hb : (B b).Nonempty
      · exact average _ hb _ hg
      have hz : Q b = fun _ ↦ bitValue false := by
        funext s
        simp [Q,Finset.not_nonempty_iff_eq_empty.mp hb,bitValue]
      rw [hz]
      exact fixed false
    refine ⟨_,branch i (hq true) (hq false),fun s hs ↦ ?_⟩
    rw [answer_mean a s H i hs F]
    rw [show (if s i then Q true s else Q false s) = Q (s i) s by cases s i <;> rfl]
    exact Finset.expect_congr rfl fun j hj ↦ he j s (feasible a s H i hs hj)
  | coins p F hp hw _ ih =>
    choose G hg he using fun j ↦ ih j H
    refine ⟨_,mix p hp hw G hg,fun s hs ↦ ?_⟩
    rw [Finset.expect_sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [he j s hs,Finset.mul_expect]

end

end FormalProof4FHE.LWE.GSWOneCircular.ControlRequests
