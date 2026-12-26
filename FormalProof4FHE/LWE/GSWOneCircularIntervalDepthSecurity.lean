import FormalProof4FHE.LWE.GSWOneCircularIntervalDepthProjection

/-! # The complete stored challenge for circuits below the specified size -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.IntervalDepth
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)

open NativeBlock (Price)
open IntervalCover (noise)
open IntervalCover.Circuit.Gates.Decode (queryPoly)

/-! ## Full fresh keys and the mask entries used by the decision -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "S" => StoredParity.Circuit.wires k
local notation "pub" => publicSamples k
local notation "g" => native k
variable (χ : ProbComp (ZMod (modulus k)))
local notation "realView" => GSWOneCircular.real (native k) N pub χ
local notation "zeroView" => GSWOneCircular.zero (native k) N pub χ
local notation "idealView" => GSWOneCircular.ideal (native k) N pub
local notation "Ks" => Bits (dimension k)
local notation "Move" => Bits (dimension k) → HelperEntropy.Observation k
local notation "Choice" => Bits (dimension k) → Finset (Fin (dimension k))
local notation "Cost" P:arg => Polynomial.eval k (queryPoly P)

local notation "offer" => ViewObserver k
local notation "view" => StoredParity.Circuit.View k
local notation "mark" => stamp (native k) (publicSamples k)
open NativeBlock (Apart Consistent shortfall)
open NativeInterior (Avoids outside outside_fixed Covers outside_offset)
open NativeInterior (Available covers_of_avoids unavailable)
open NativeParity (offset offset_run)
open NativePublic (run)
open Switch.Slice.Partial.Graph.Gates.Unread (Entries uses miss failure_bound)
open NativeSize (Reads)

noncomputable def error (T : Choice) (d : offer) :=
  𝔼 s, |law k χ mark s d - law k χ (outside k T) s d|

theorem equal (T : Choice) (s : Ks) (d : offer) (h : Covers k d s (T s)) :
    law k χ mark s d = law k χ (outside k T) s d := by
  obtain ⟨R,hR,he⟩ := h
  rw [law,law,offset_run,offset_run χ s (outside k T s),outside_offset k T s,← he]
  unfold run score
  apply congrArg ENNReal.toReal
  apply probOutput_congr rfl
  simp only [Tangent.Twin.fixed,bind_assoc,LawfulMonad.pure_bind]
  let e := Equiv.addRight R
  conv_rhs => rw [← evalDist_bind_bijective_uniform_cross e e.bijective]
  refine evalDist_bind_congr' _ fun A ↦ ?_
  refine evalDist_bind_congr' _ fun noise ↦ ?_
  simp only [liftObserver,show e A = A + R by rfl,Prod.mk_add_mk,add_zero,vecMul_add]
  rw [hR,show binaryEmbed s ᵥ* A + binaryEmbed s ᵥ* R + noise + offset s (outside k T s) =
      binaryEmbed s ᵥ* A + noise + (offset s (outside k T s) + binaryEmbed s ᵥ* R) by abel]

theorem error_unit (T : Choice) (s : Ks) (d : offer) :
    |law k χ mark s d - law k χ (outside k T) s d| ≤ 1 := by
  have h (Z : Move) : law k χ Z s d ∈ Set.Icc (0:ℝ) 1 := by
    refine ⟨ENNReal.toReal_nonneg, ?_⟩
    apply ENNReal.toReal_le_of_le_ofReal (by norm_num)
    rw [ENNReal.ofReal_one]
    exact probOutput_le_one
  exact abs_sub_le_iff.mpr ⟨sub_le_self _ (h _).1 |>.trans (h _).2,
    sub_le_self _ (h _).1 |>.trans (h _).2⟩

theorem reading_bound (T : Choice) (V : Entries N) (ha : ∀ s, Avoids k (T s) V)
    (f : view → Bool) (hf : uses g pub f V) :
    error k χ T (fun x ↦ pure (f x)) ≤ Switch.Slice.Partial.Graph.Gates.Unread.loss k := by
  refine le_trans (Finset.expect_le_expect fun s _ ↦ ?_) (failure_bound V)
  by_cases hs : Available k V s
  · rw [equal k χ T s _ (covers_of_avoids k _ V (ha s) s hs f hf),sub_self,abs_zero]
    refine Finset.sum_nonneg fun _ _ ↦ ?_
    unfold miss
    split <;> norm_num
  exact (error_unit k χ T s _).trans (unavailable k V s hs)
/-- A shift fixed by the bits outside a free block. -/
theorem translated (P : Polynomial ℕ) {d : ℕ} {δ : ℝ}
    (hp : Price k χ d (Cost P) 1 δ) (hδ : 0 ≤ δ)
    (f : ViewObserver k) (hf : Mixture S f (P.eval k)) (T : Choice) (ht : Consistent T)
    (Z : Move) (hz : ∀ s v, Apart (T s) s v → Z v = Z s) :
    |(𝔼 s, law k χ Z s f) - score idealView f| ≤ δ + 𝔼 s, shortfall k d (T s) := by
  let F := NativeResize.query k f ∘ Z
  have hg (s : Ks) := NativeResize.query_gate k _ P hf (Z s)
  have hm (s : Ks) : NativeBlock.Few k F (T s) s 1 := by
    refine ⟨{NativeBlock.row k (F s)},by simp,fun v hv ↦ ?_⟩
    simp only [Finset.mem_singleton,F,Function.comp_apply,hz s v hv]
  have hu := NativeBlock.priced k χ hp hδ F hg T ht hm
  rw [← Finset.expect_const (ι := Ks) Finset.univ_nonempty (score idealView f),
    ← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans ?_
  simp only [NativeBlock.loss,F,Function.comp_apply,NativeResize.query_fair] at hu
  exact hu

theorem compare_key (P : Polynomial ℕ) {d : ℕ} {δ : ℝ}
    (hp : Price k χ d (Cost P) 1 δ) (hδ : 0 ≤ δ)
    (f : ViewObserver k) (hf : Mixture S f (P.eval k)) (T : Choice) (ht : Consistent T) :
    advantage g N pub χ f ≤ error k χ T f +
      (δ + 𝔼 s, shortfall k d (T s)) + (δ + 𝔼 s, shortfall k d (T s)) := by
  have hu := translated k χ P hp hδ f hf T ht (outside k T) (outside_fixed k T ht)
  have hz := translated k χ P hp hδ f hf T ht 0 (fun _ _ _ ↦ rfl)
  change |score realView f - score zeroView f| ≤ _
  rw [real_law,zero_law]
  refine (abs_sub_le _ (score idealView f) _).trans
    (add_le_add ?_ ((abs_sub_comm _ _).le.trans hz))
  refine (abs_sub_le _ (𝔼 s, law k χ (outside k T) s f) _).trans (add_le_add ?_ hu)
  rw [← Finset.expect_sub_distrib]
  exact Finset.abs_expect_le _ _
theorem reads_bound (P : Polynomial ℕ) {d : ℕ} {δ : ℝ}
    (hp : Price k χ d (Cost P) 1 δ) (hδ : 0 ≤ δ)
    (f : view → Bool) (hf : Mixture S (fun x ↦ pure (f x)) (P.eval k)) (hr : Reads k d f) :
    advantage g N pub χ (fun X ↦ pure (f X)) ≤ Switch.Slice.Partial.Graph.Gates.Unread.loss k + δ + δ := by
  obtain ⟨A,V,hd,ha,hf'⟩ := hr
  have hu := compare_key k χ P hp hδ _ hf (fun _ ↦ A) (fun _ _ _ ↦ rfl)
  have hz : shortfall k d A = 0 := ite_eq_right (not_lt.mpr hd)
  simp only [hz,Finset.expect_const Finset.univ_nonempty,add_zero] at hu
  exact hu.trans (add_le_add (add_le_add (reading_bound k χ (fun _ ↦ A) V
    (fun _ ↦ ha) f hf') le_rfl) le_rfl)

end

/-! ## The size of a circuit given every bit of the fresh key -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "S" => StoredParity.Circuit.wires k
local notation "pub" => publicSamples k
local notation "g" => native k
local notation "view" => StoredParity.Circuit.View k
local notation "Cost" P:arg => Polynomial.eval k (queryPoly P)
open NativeSize (Limit read_of_limit)
open Switch.Slice.Partial.Graph.Gates.Unread (minimum negligible_loss)
local notation "fee" => Switch.Slice.Partial.Graph.Gates.Unread.loss

theorem finite (χ : ProbComp (ZMod (modulus k))) (P : Polynomial ℕ) {d b : ℕ} {δ : ℝ}
    (hp : Price k χ d (Cost P) 1 δ) (hδ : 0 ≤ δ)
    (f : ViewObserver k) (hf : Mixture S f b) (hb : b ≤ P.eval k) (h : Limit k d b) :
    advantage g N pub χ f ≤ fee k + δ + δ := by
  let _ : Fintype (view) := Fintype.ofEquiv _ (encoding g N pub).symm
  obtain ⟨u,hu,ha⟩ := Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.fix _ hf
    (GSWOneCircular.real g N pub χ) (GSWOneCircular.zero g N pub χ)
  have hm : Mixture S (fun X ↦ pure (u X)) (P.eval k) := by
    refine ⟨Unit,inferInstance,fun _ ↦ 1,fun _ ↦ u,fun _ ↦ zero_le_one,
      by simp,fun _ ↦ hu.budget hb,fun X ↦ ?_⟩
    simp
  exact ha.trans (reads_bound k χ P hp hδ u hm (read_of_limit k hu h))

theorem enough {d b : ℕ} (hd : 0 < d) (hu : d ≤ (k+1)^5)
    (h : b * (2*d) < (k+1)^15) : Limit k d b := by
  let z := (k+1)^5
  let m := z/d
  have hm : 0 < m := Nat.div_pos hu hd
  have hz : m*d ≤ z := Nat.div_mul_le_self z d
  have hx : z ≤ 2*(m*d) := by
    have hh : z - d < m*d := Nat.lt_div_mul_self hd hu
    have hd' : d ≤ m*d := Nat.le_mul_of_pos_left d hm
    omega
  have hn : N = 2*z := Correction.Worst.Padding.dim_formula _
  have hs : z ≤ minimum k := by
    rw [minimum,hn]
    have he : k+1 ≤ z := Nat.le_self_pow (by decide : 5 ≠ 0) _
    omega
  refine ⟨m,hm,lt_of_mul_lt_mul_right ?_ (show 0 ≤ 2*d by omega)⟩
  refine h.trans_le ?_
  calc
    (k+1)^15 = z * (z*z) := by unfold z; ring
    _ ≤ 2*(m*d) * (z*z) := Nat.mul_le_mul_right _ hx
    _ = m*z*z*(2*d) := by ring
    _ ≤ _ := by
      rw [← Nat.mul_sub]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) hs)

end

/-! ## Full keys up to a subpolynomial factor below the fifteenth power -/

section

open Switch.Slice.Partial.Graph.Gates.Unread (negligible_loss)

def Full (D : ℕ → ℕ) :=
  ∀ f : ∀ i, ViewObserver i,
    (∀ᶠ i in atTop, ∃ b, Mixture (StoredParity.Circuit.wires i) (f i) b ∧
      b * (2*D i) < (i+1)^15) →
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (noise i) (f i)))

theorem full {D : ℕ → ℕ} (h : Valid D) : Full D := by
  let P : Polynomial ℕ := (Polynomial.X+1)^15
  obtain ⟨ε,hε,he⟩ := h.priced (queryPoly P) 1
  intro f hf
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add
    (negligible_ofReal_add negligible_loss hε) hε)
  filter_upwards [hf,he,h.small 1,h.grows.eventually (eventually_ge_atTop 1)] with i hi hu hs hd
  obtain ⟨b,hb,hg⟩ := hi
  rw [Polynomial.eval_one] at hu
  rw [pow_one] at hs
  have ht : D i ≤ (i+1)^5 := by
    have := Nat.le_self_pow (by decide : 5 ≠ 0) (i+1)
    omega
  have hp : b ≤ P.eval i := by
    simp only [P,Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one]
    exact (Nat.le_mul_of_pos_right _ (by omega : 0 < 2*D i)).trans hg.le
  exact ENNReal.ofReal_le_ofReal (finite i (noise i) P hu.2 hu.1 _ hb hp (enough i hd ht hg))

theorem near (hl : Hard dimension) (a : ℕ) (ha : 0 < a)
    (f : ∀ i, ViewObserver i)
    (hf : ∀ᶠ i in atTop, ∃ b, Mixture (StoredParity.Circuit.wires i) (f i) b ∧
      b^a * i ≤ ((i+1)^15)^a) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (noise i) (f i))) := by
  obtain ⟨D,hD⟩ := growing hl
  apply full hD f
  filter_upwards [hf,hD.small (a+1),hD.grows.eventually
    (eventually_ge_atTop 1)] with i hi hs hd
  obtain ⟨b,hb,he⟩ := hi
  refine ⟨b,hb,?_⟩
  by_cases h : b = 0
  · rw [h,zero_mul]
    positivity
  apply (Nat.pow_lt_pow_iff_left ha.ne').mp
  rw [mul_pow]
  have ht : (2*D i)^a < i :=
    (Nat.pow_lt_pow_right (by omega : 1 < 2*D i) (Nat.lt_succ_self _)).trans_le hs
  exact (Nat.mul_lt_mul_of_pos_left ht (by positivity)).trans_le he

/-- The observer receives the entire stored key, with the same public rows
in the fresh and zero branches. Any fixed multiple of (k+1)^14 gates fits. -/
theorem polynomial (hl : Hard dimension) (P : Polynomial ℕ) (f : ∀ i, ViewObserver i)
    (hf : Small f P) (c : ℕ) (h : ∀ᶠ i in atTop, P.eval i ≤ c * (i+1)^14) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (noise i) (f i))) := by
  apply near hl 2 (by decide)
  filter_upwards [h,eventually_ge_atTop (c^2)] with i hi hc
  refine ⟨P.eval i,hf i,?_⟩
  calc
    _ ≤ (c*(i+1)^14)^2 * i := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hi _)
    _ = c^2 * i * (i+1)^28 := by ring
    _ ≤ (i+1) * (i+1) * (i+1)^28 := by gcongr <;> omega
    _ = _ := by ring

end

end FormalProof4FHE.LWE.GSWOneCircular.IntervalDepth
