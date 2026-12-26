import FormalProof4FHE.LWE.GSWOneCircularNativeHybridSecurity

/-! # Approximate responses to systems of Boolean polynomial equations -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeHybrid
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open HelperEntropy
open NativeHints
open NativeAux

section

open NativeCube (Tree Dual Degree gate_bound dual_add dual_scale dual_constant
  dual_mono dual_blend tree_dual)
open BoundedMoment
variable {n r b : ℕ}
local notation "Fn" => Bits n → ℝ
local notation "Pred" => Bits n → Bool

def Pass {I : Type} (L : Finset I) (p : I → Pred) (t : I → Bool) (s : Bits n) :=
  ∀ i ∈ L, p i s = t i

theorem restrict_system {I : Type} (L : Finset I) {p : I → Pred}
    (hp : ∀ i, Degree r (p i)) (t : I → Bool) {J : Fn} {a : ℝ} (h : Dual r a J) :
    Dual r a (fun s ↦ if Pass L p t s then J s else 0) := by
  induction L using Finset.induction_on with
  | empty => simpa only [Pass,Finset.notMem_empty,IsEmpty.forall_iff,implies_true,
      forall_const,ite_true] using h
  | @insert i L hi ih =>
    have he (s : Bits n) : Pass (insert i L) p t s ↔ p i s = t i ∧ Pass L p t s := by
      simp [Pass]
    convert gate_bound ih (hp i) (t i) using 1
    funext s
    rw [he]
    split_ifs <;> tauto

theorem restrict_failure {I : Type} (L : Finset I) {p : I → Pred}
    (hp : ∀ i, Degree r (p i)) (t : I → Bool) {J : Fn} {a : ℝ} (h : Dual r a J) :
    Dual r (a+a) (fun s ↦ if Pass L p t s then 0 else J s) := by
  have hd := dual_add h (dual_scale (restrict_system L hp t h) (-1))
  norm_num only [abs_neg,abs_one,one_mul,neg_one_mul] at hd
  convert hd using 1
  funext s
  split <;> simp

theorem system_split {I : Type} (L : Finset I) {p : I → Pred}
    (hp : ∀ i, Degree r (p i)) (t : I → Bool) {J K : Fn} {a c : ℝ}
    (h : Dual r a J) (g : Dual r c K) :
    Dual r (a+(c+c)) (fun s ↦ if Pass L p t s then J s else K s) := by
  convert dual_add (restrict_system L hp t h) (restrict_failure L hp t g) using 1
  funext s
  split <;> simp

theorem system_dual {I : Type} (L : Finset I) {p : I → Pred}
    (hp : ∀ i, Degree r (p i)) (t : I → Bool) :
    Dual r 1 (fun s ↦ if Pass L p t s then 1 else 0) :=
  restrict_system L hp t (dual_constant (by norm_num))

/-- A single equation costs one unit. Testing a system and continuing in
either case costs two. A system that sends failures to zero costs nothing. -/
inductive Protocol {n : ℕ} (r : ℕ) : ℕ → (Bits n → ℝ) → Prop
  | basic {b : ℕ} {f : Bits n → ℝ} (hf : Tree r b f) : Protocol r b f
  | filter {b : ℕ} {I : Type} (L : Finset I) {p : I → Bits n → Bool}
      (hp : ∀ i, Degree r (p i)) (t : I → Bool) {f : Bits n → ℝ}
      (hf : Protocol r b f) :
      Protocol r b (fun s ↦ if Pass L p t s then f s else 0)
  | one {b : ℕ} {p : Bits n → Bool} (hp : Degree r p) {f g : Bits n → ℝ}
      (hf : Protocol r b f) (hg : Protocol r b g) :
      Protocol r (b+1) (fun s ↦ if p s then f s else g s)
  | system {b : ℕ} {I : Type} (L : Finset I) {p : I → Bits n → Bool}
      (hp : ∀ i, Degree r (p i)) (t : I → Bool) {f g : Bits n → ℝ}
      (hf : Protocol r b f) (hg : Protocol r b g) :
      Protocol r (b+2) (fun s ↦ if Pass L p t s then f s else g s)
  | random {b : ℕ} {I : Type} [Fintype I] (μ : ProbComp I)
      (f : I → Bits n → ℝ) (hf : ∀ i, Protocol r b (f i)) :
      Protocol r b (fun s ↦ expectation μ (fun i ↦ f i s))

theorem protocol_dual {f : Fn} (h : Protocol r b f) : Dual r (2^b) f := by
  induction h with
  | basic hf => exact tree_dual hf
  | filter L hp t _ ih => exact restrict_system L hp t ih
  | @one b p hp f g _ _ hf hg =>
    have he : (fun s ↦ if p s then f s else g s) = fun s ↦
        (if p s = true then f s else 0) + (if p s = false then g s else 0) := by
      funext s; cases p s <;> simp
    rw [he,pow_succ,mul_two]
    exact dual_add (gate_bound hf hp true) (gate_bound hg hp false)
  | @system b I L p hp t f g _ _ hf hg =>
    apply dual_mono (system_split L hp t hf hg)
    rw [pow_add]
    linarith [show 0 ≤ (2:ℝ)^b by positivity]
  | random μ f _ ih => exact dual_blend μ ih

theorem sum_dual {I : Type} [Fintype I] {f : I → Bits n → ℝ}
    (h : ∀ i, Dual r 1 (f i)) (hc : Fintype.card I ≤ 2^b) :
    Dual r (2^b) (fun s ↦ ∑ i, f i s) := by
  intro g a ha hg
  simp only [Finset.mul_sum,Finset.expect_sum_comm]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hx := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ h i g a ha hg)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,one_mul] at hx
  exact hx.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) ha)

end

/-! ## Allowing a negligible error and exponentially many exceptions on each batch -/

section

open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Mini.Remix (atRoot smaller)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
variable (k : ℕ)
local notation "N" => dimension k
local notation "Obs" => HelperEntropy.Observation k

open Mini.Remix (square_bound index_negligible poly_mono)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open IntervalCover.Circuit.Gates.Decode (queryPoly)
open LeftoverHash (binarySubsetSum)
open Extrapolate (score)
local notation "Scores" => HelperEntropy.Observation k → Bits (dimension k) → ℝ

local notation "Observers" => Finset (Fin (dimension k)) → ViewObserver k
open NativeProtocol (atMessage orbit disclosed disclosed_le Efficient undo)
open Tangent.Clique (guessAt)

open NativeBias (dither dither_bound simulate shiftedView takeRows uniform_average
  iid_average pay payoff correlated independentMean mean_law mean_uniform)
open TFHE.NoiseBounds

open NativeCube (Room Enough lowBits)
variable {r b a : ℕ}
open NativeBias (Transfer)

local notation "Budget" => NativeHints.budget k
open NativeProtocol (pull_rank Robust Approx)

open NativeCube (FitsDegree fits_room fits_offset fixed_degree)
open NativeBias (orbitBits)

def Approximate (r b : ℕ) (E : Observers) (η : ℝ) :=
  ∀ X, ∃ f, Protocol r b f ∧ ∃ L : Finset (Bits N), L.card ≤ Budget ∧
    (∀ s ∈ L, |orbitBits k E X s - f s| ≤ 1) ∧
    (∀ s ∉ L, |orbitBits k E X s - f s| ≤ η)

theorem robust_zero {F : Scores} {η : ℝ} (he : ∀ X s, |F X s| ≤ η) :
    Approx F Budget η := by
  refine ⟨Unit,inferInstance,fun _ ↦ 1,fun _ ↦ 0,fun _ ↦ zero_le_one,by simp,?_,?_,?_⟩
  · intro _
    change (0 : Matrix (Obs) (Bits N) ℝ).rank ≤ _
    simp
  · simp
  · simpa using he

theorem approximate_combined (hr : FitsDegree k r) (hb : b ≤ NativeCube.allowance k r)
    {E : Observers} {η : ℝ} (hp : 0 ≤ η) (h : Approximate k r b E η) :
    Combined k E η := by
  choose F hF L hL hi he using h
  refine ⟨r,_,fits_room k r hr,fits_offset k r hr,F,fun X ↦
    NativeCube.dual_mono (protocol_dual (hF X)) (pow_le_pow_right₀ (by norm_num) hb),?_⟩
  let B := fun X s ↦ if s ∈ L X then 0 else orbitBits k E X s - F X s
  refine ⟨B,robust_zero k (fun X s ↦ ?_),fun X ↦ ?_⟩
  · unfold B
    split
    · rwa [abs_zero]
    · exact he X s (by assumption)
  · refine le_trans ?_ (Nat.cast_le.mpr (hL X))
    have hid : (↑(L X).card : ℝ) = ∑ s : Bits N, if s ∈ L X then (1 : ℝ) else 0 := by
      simp
    rw [hid]
    apply Finset.sum_le_sum
    intro s _
    simp only [Pi.sub_apply,B]
    split
    next hmem =>
      rw [sub_zero]
      simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hi X s hmem) 2
    · simp

theorem approximate_original (hl : Hard dimension) (P : Polynomial ℕ)
    (d : ∀ i, ViewObserver i) (hd : Small d P) (r : ℕ) (η : ℕ → ℝ)
    (hp : ∀ i, 0 ≤ η i) (hη : negligible (fun i ↦ ENNReal.ofReal (η i)))
    (h : ∀ᶠ i in atTop, Approximate i r (NativeCube.allowance i r) (undo i (d i)) (η i)) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (d i))) := by
  apply combined_original hl P d hd η hη
  filter_upwards [h,fixed_degree r] with i hi hr
  exact approximate_combined i hr le_rfl (hp i) hi

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeHybrid
