import FormalProof4FHE.LWE.GSWOneCircularIntervalBitsProducts

/-! # Sparse digit sets and adaptive access to the key -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.IntervalBits
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)

open GSWQuadraticPreimageGSW
open NativeParity (offset offset_run)
open NativePatch (patch)
open NativeHints (address response)
open NativeInterior (outside outside_offset)
open NativeBlock (Price)
open IntervalCover (radiusAt noise)
open IntervalDepth (law observe)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

/-! ## A squared logarithmic band makes the lower levels negligible -/

section

variable (k : ℕ)
local notation "W" => width k
local notation "q" => modulus k

open scoped Topology

def band (i : ℕ) := (Nat.log 2 i+1)^2

theorem log_grows : Tendsto (Nat.log 2) atTop atTop := by
  refine tendsto_atTop.2 fun n ↦ ?_
  filter_upwards [eventually_ge_atTop (2^n)] with i hi
  exact Nat.le_log_of_pow_le (by decide) hi

theorem band_small (a : ℕ) : ∀ᶠ i in atTop, (band i)^a ≤ i := by
  let P : Polynomial ℕ := ((Polynomial.X+1)^2)^a
  filter_upwards [log_grows.eventually (eventually_polynomial_lt P),eventually_ge_atTop 1]
    with i hi hp
  refine le_trans ?_ (Nat.pow_log_le_self 2 (by omega : i ≠ 0))
  simpa only [band,P,Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_X,
    Polynomial.eval_one] using hi.le

theorem decay : negligible (fun i ↦ ENNReal.ofReal ((1/2:ℝ)^band i)) := by
  rw [negligible_ofReal_iff (fun _ ↦ by positivity)]
  intro b
  have ht : Tendsto (fun i : ℕ ↦ (i:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  refine squeeze_zero' (Eventually.of_forall fun i ↦ by positivity) ?_ ht
  filter_upwards [log_grows.eventually (eventually_ge_atTop b),eventually_ge_atTop 1]
    with i hi hp
  have h : i^b * i ≤ 2^band i := by
    rw [← pow_succ]
    refine (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) i).le _).trans ?_
    rw [← pow_mul,band,pow_two]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (Nat.succ_le_succ hi))
  change (i:ℝ)^b * (1/2:ℝ)^band i ≤ (i:ℝ)⁻¹
  rw [div_pow,one_pow,← mul_div_assoc,mul_one,← one_div,div_le_div_iff₀
    (by positivity) (by positivity),one_mul]
  exact_mod_cast h

noncomputable def factor : Polynomial ℕ := 2 * IntervalCover.poly

theorem loss_bound (hk : IntervalCover.Ready k) {h : ℕ} (hh : h ≤ W) :
    loss k h ≤ (count k:ℝ) * (((factor+2).eval k : ℕ) * (1/2:ℝ)^h) := by
  unfold loss Reduction.loss
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [Polynomial.eval_add,Polynomial.eval_ofNat,Nat.cast_add,Nat.cast_ofNat,add_mul]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hh) (by norm_num))
  rw [div_pow,one_pow,← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity)]
  have he : 2^(W-h) * 2^h ≤ factor.eval k * (2 * radiusAt k + 1) := by
    rw [← pow_add,Nat.sub_add_cancel hh,show 2^W = q by unfold modulus; rfl,
      ← IntervalCover.radius_factor hk,factor,Polynomial.eval_mul,Polynomial.eval_ofNat]
    exact Nat.mul_le_mul (IntervalCover.factor_bounds k).2 (by omega)
  exact_mod_cast he

theorem loss_small : negligible (fun i ↦ ENNReal.ofReal (loss i (band i))) := by
  refine negligible_of_eventuallyLE ?_ (scaled rowPolynomial (scaled (factor + 2) decay))
  filter_upwards [band_small 1,IntervalCover.eventually_ready] with i hi hr
  rw [pow_one] at hi
  rw [rowPolynomial_eval]
  exact ENNReal.ofReal_le_ofReal (loss_bound i hr
    (hi.trans ((Nat.le_succ _).trans (Nat.le_self_pow (by decide : 2 ≠ 0) _))))

end

/-! ## Recording the exact positions of the unused raw bits -/

section

variable (k : ℕ)
local notation "W" => width k
local notation "Raw" => HelperEntropy.Observation k
local notation "Fun" => HelperEntropy.Observation k → ℝ

variable (T : Finset (Fin (dimension k))) (h : ℕ)
local notation "start" => width k - h
open NativeHints (address_pair address_body address_public)
open NativePatch (patch_offset mask_slot public_slot body_slot)

local notation "Bit" => Option (Fin (dimension k)) × Fin (count k) × Fin (width k)
local notation "Pick" => Fin (dimension k) → Fin (dimension k) → Fin (width k) →
  Fin (width k) → Option (Fin (dimension k))

def read (X : Raw) (u : Bit) := digit k X u.1 u.2.1 u.2.2.val

def Omits (E : Finset (Bit)) (F : Fun) :=
  ∀ X Y, (∀ u, u ∉ E → read k X u = read k Y u) → F X = F Y

def Hidden (E : Finset (Bit)) :=
  ∀ c i j d, address k c = some (i,j,d) → i ∈ T → j ∈ T → i ≠ j → start ≤ d.val →
    ∀ l : Fin W, d.val ≤ l.val → ∃ r, Eligible k i j r ∧ (r,c,l) ∈ E

theorem sparse_of_omits (F : Fun) (E : Finset (Bit)) (ho : Omits k E F)
    (hh : Hidden k T h E) : Sparse k T h F := by
  intro c i j d hd hi hj hij hs l hl hw
  obtain ⟨r,hr,he⟩ := hh c i j d hd hi hj hij hs ⟨l,hw⟩ hl
  refine ⟨r,hr,fun X hx ↦ ho _ _ ?_⟩
  rintro ⟨a,b,t⟩ ht
  apply elsewhere k X r a c b hw t.isLt hx
  rintro ⟨rfl,rfl,heq⟩
  exact ht (by rw [show t = ⟨l,hw⟩ from Fin.ext heq]; exact he)

def top : Finset (Fin W) := Finset.univ.filter fun d ↦ start ≤ d.val

theorem top_card : (top k h).card ≤ h := by
  let f := fun i : Fin W ↦ i.val - (W-h)
  have hs : (top k h).image f ⊆ Finset.range h := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    have := (Finset.mem_filter.mp hi).2
    rw [Finset.mem_range]
    unfold f
    omega
  have hf : Set.InjOn f (top k h) := by
    intro i hi j hj he
    have := (Finset.mem_filter.mp hi).2
    have := (Finset.mem_filter.mp hj).2
    apply Fin.ext
    unfold f at he
    omega
  rw [← Finset.card_image_of_injOn hf]
  exact (Finset.card_le_card hs).trans_eq (Finset.card_range h)

def Choices (r : Pick) := ∀ i j d l, Eligible k i j (r i j d l)

def positions (r : Pick) : Finset (Bit) :=
  let D := top k h
  let E := (T ×ˢ (T ×ˢ (D ×ˢ D))).filter fun x ↦
    x.1 ≠ x.2.1 ∧ x.2.2.1.val ≤ x.2.2.2.val
  E.image fun (i,j,d,l) ↦ (r i j d l,levelRow k (i,j.succ) d,l)

theorem positions_card (r : Pick) : (positions k T h r).card ≤ (T.card*h)^2 := by
  unfold positions
  dsimp only
  refine Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans ?_)
  simp only [Finset.card_product]
  refine (Nat.mul_le_mul_left T.card (Nat.mul_le_mul_left T.card
    (Nat.mul_le_mul (top_card k h) (top_card k h)))).trans_eq ?_
  ring

theorem hidden (r : Pick) (hr : Choices k r) : Hidden k T h (positions k T h r) := by
  intro c i j d hd hi hj hij hs l hl
  have hc : c = levelRow k (i,j.succ) d := by
    revert hd
    apply NativePad.columns k (P := fun c ↦ address k c = some (i,j,d) →
      c = levelRow k (i,j.succ) d) _ _ c
    · intro u
      simp [address_public]
    intro u v w
    cases v using Fin.cases with
    | zero => simp [address_body]
    | succ x =>
      rw [address_pair]
      intro hh
      cases hh
      rfl
  refine ⟨_,hr i j d l,Finset.mem_image.mpr ⟨(i,j,d,l),?_,?_⟩⟩
  · have hm (b : Fin W) (hb : start ≤ b.val) : b ∈ top k h :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi,Finset.mem_product.mpr
      ⟨hj,Finset.mem_product.mpr ⟨hm d hs,hm l (hs.trans hl)⟩⟩⟩,hij,hl⟩
  rw [hc]

end

/-! ## Different decisions about which bits to read on different paths -/

section

variable (k : ℕ)
local notation "Raw" => HelperEntropy.Observation k
local notation "Fun" => HelperEntropy.Observation k → ℝ

variable (T : Finset (Fin (dimension k))) (h : ℕ)
open NativeHints (address_pair address_body address_public)
open NativePatch (patch_offset mask_slot public_slot body_slot)

local notation "Bit" => Option (Fin (dimension k)) × Fin (count k) × Fin (width k)
local notation "Pick" => Fin (dimension k) → Fin (dimension k) → Fin (width k) →
  Fin (width k) → Option (Fin (dimension k))

/-- A trace fixes the bits that have been read. Changing unused bits
cannot change the trace or the decision. These sets need only exist. -/
def Adaptive (F : Fun) :=
  ∃ (I : Type) (_ : Fintype I) (trace : Raw → I), ∀ i,
    ∃ E : Finset (Bit), Hidden k T h E ∧ ∀ X, trace X = i → ∀ Y,
      (∀ u, u ∉ E → read k X u = read k Y u) → trace Y = i ∧ F X = F Y

theorem pieces (F : Fun) (hf : Adaptive k T h F) : Pieces k T h F := by
  obtain ⟨I,_,trace,htr⟩ := hf
  let G := fun i X ↦ if trace X = i then F X else 0
  refine ⟨I,inferInstance,G,?_,fun X ↦ by simp [G]⟩
  intro i
  obtain ⟨E,hE,ht⟩ := htr i
  refine sparse_of_omits k T h _ E ?_ hE
  intro X Y he
  unfold G
  by_cases hx : trace X = i
  · obtain ⟨hy,hf⟩ := ht X hx Y he
    rw [ite_eq_left hx,ite_eq_left hy,hf]
  have hy : trace Y ≠ i := fun hy ↦ hx (ht Y hy X (fun u hu ↦ (he u hu).symm)).1
  rw [ite_eq_right hx,ite_eq_right hy]

theorem fixed (E : Finset (Bit)) (hh : Hidden k T h E) (F : Fun) (hf : Omits k E F) :
    Adaptive k T h F := by
  exact ⟨Unit,inferInstance,fun _ ↦ (),fun _ ↦ ⟨E,hh,fun X _ Y he ↦ ⟨rfl,hf X Y he⟩⟩⟩

theorem by_choice (r : Pick) (hr : Choices k r) (F : Fun)
    (hf : Omits k (positions k T h r) F) : Adaptive k T h F :=
  fixed k T h _ (hidden k T h r hr) F hf

theorem responses : Choices k (fun _ _ _ _ ↦ none) := fun _ _ _ _ ↦ Or.inl rfl

theorem masks : Choices k (fun _ j _ _ ↦ some j) := fun _ _ _ _ ↦ Or.inr (Or.inr rfl)

end

end FormalProof4FHE.LWE.GSWOneCircular.IntervalBits
