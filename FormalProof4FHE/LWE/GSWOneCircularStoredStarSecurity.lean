import FormalProof4FHE.LWE.GSWOneCircularStoredStarProduct

/-! # Stored security on a smaller sphere of changed vertices -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredStar
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open ActiveSet (Full)
open IntervalCover (noise)
open DigitSlice (Observers)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open FreeSet (aux rounds)
open PrecisionBudget (span)

open FreeSet (amount)

/-! ## A smaller sphere for changing endpoints in each column -/

section
variable (k : ℕ)
local notation "K" => (k+1)
local notation "N" => dimension k
local notation "d" => aux k
local notation "w" => width (FreeSet.index k)
local notation "m" => amount k
local notation "L" => span k
local notation "r" => rounds k
local notation "c₀" => (Nat.log 2 (rounds k) + 1)

def radius := 32*r^2*c₀
def sets := Finset.univ.powersetCard (α := Fin N) (radius k)
local notation "h₀" => radius k
local notation "T₀" => sets k

theorem small (hr : 1 ≤ r) : h₀ ≤ m := by
  have hh : c₀ ≤ r := Nat.log_lt_self 2 (by omega)
  unfold radius FreeSet.amount
  rw [pow_succ r 2,← mul_assoc]
  gcongr
  norm_num

theorem compress (hr : 1 ≤ r) : 2*h₀ + 1 ≤ 2^(10*c₀) := by
  have hh : c₀ ≤ r := Nat.log_lt_self 2 (by omega)
  have ht : r ≤ 2^c₀ := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le
  calc
    _ ≤ 2^7*r^3 := by
      unfold radius
      have h := Nat.mul_le_mul_left (32*r^2) hh
      rw [pow_succ r 2]
      simp only [mul_assoc] at h ⊢
      have hp : 0 < r^2*r := by positivity
      omega
    _ ≤ 2^7*(2^c₀)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht _)
    _ = 2^(7+c₀*3) := by rw [pow_add 2 7,pow_mul 2 c₀ 3]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

theorem bits (hr : 1 ≤ r) : 10*c₀*d + 2*w ≤ L*(3*h₀) := by
  have he : 2*w ≤ 2*c₀*r*w := Nat.mul_le_mul_right _
    (by have ht : 0 < c₀*r := by positivity
        rw [mul_assoc]; omega)
  calc
    _ ≤ 22*c₀*r*w := by unfold aux; nlinarith only [he]
    _ ≤ 22*c₀*r*(4*(L*r)) := Nat.mul_le_mul_left _ (FreeSet.above k hr)
    _ = L*(88*r^2*c₀) := by ring
    _ ≤ _ := by
      unfold radius
      rw [← mul_assoc 3,← mul_assoc 3]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))

theorem capacity (hr : 1 ≤ r) : (2*h₀+1)^d * 2^(2*w) ≤ K^(3*h₀) := by
  calc
    _ ≤ (2^(10*c₀))^d * 2^(2*w) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (compress k hr) _)
    _ = 2^(10*c₀*d+2*w) := by rw [pow_add,pow_mul 2 (10*c₀) d]
    _ ≤ 2^(L*(3*h₀)) := Nat.pow_le_pow_right (by decide) (bits k hr)
    _ ≤ _ := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (Nat.succ_ne_zero k)) _

theorem many (hr : 1 ≤ r) (hs : m ≤ L) : K^(4*h₀) ≤ (T₀).card := by
  have hh : h₀ ≤ K := (small k hr).trans (hs.trans (Nat.log_le_self _ _))
  have ht : h₀ * K^4 ≤ K^5 := by
    rw [pow_succ K 4,mul_comm (K^4)]
    exact Nat.mul_le_mul_right _ hh
  have hp : K ≤ K^5 := Nat.le_self_pow (by decide) _
  rw [sets,Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin,pow_mul]
  refine FreshSphere.choose_lower ?_
  rw [Switch.Slice.Partial.Graph.Owners.Combined.Active.size_eq]
  omega

theorem enough (hr : 1 ≤ r) (hs : m ≤ L) {l : ℕ} (hl : l ≤ K^h₀) :
    Plenty k T₀ h₀ l := by
  refine ⟨fun A hA ↦ (Finset.mem_powersetCard.mp hA).2.le,?_⟩
  rw [mul_assoc]
  refine (Nat.mul_le_mul hl (capacity k hr)).trans ?_
  rw [← pow_add,show h₀+3*h₀ = 4*h₀ by omega]
  exact many k hr hs

end

theorem smaller (c : ℕ) : ∀ᶠ i in atTop, c * radius i ≤ amount i := by
  filter_upwards [FreeSet.growing.eventually (IntervalBits.band_small 1),
    FreeSet.growing.eventually (IntervalBits.log_grows.eventually (eventually_ge_atTop c))]
      with i hb hc
  simp only [IntervalBits.band,pow_one] at hb
  change c ≤ Nat.log 2 (rounds i) at hc
  let z := Nat.log 2 (rounds i)+1
  have h : c * z ≤ rounds i :=
    (Nat.mul_le_mul_right z (show c ≤ z by unfold z; omega)).trans (by rw [← sq]; exact hb)
  calc
    _ = 32*(rounds i)^2*(c*z) := by unfold radius z; ring
    _ ≤ 32*(rounds i)^2*rounds i := Nat.mul_le_mul_left _ h
    _ ≤ _ := by
      unfold amount
      rw [pow_succ (rounds i) 2,← mul_assoc 128]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))

/-! ## Security of the stored interval key after changing selected product endpoints -/

section
variable (k : ℕ)
local notation "m" => amount k
local notation "offer" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k
local notation "µ" => noise k
local notation "fair" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "realView" => GSWOneCircular.real (native k) (dimension k) (publicSamples k) (noise k)
local notation "adv" => advantage (native k) (dimension k) (publicSamples k) (noise k)
local notation "Y" => Affine.Body k
local notation "Rows" => Finset (Fin (dimension k))
local notation "Ks" => Bits (dimension k)
local notation "regular" => OuterLWE.Secure FreeSet.index aux
local notation "Layout" => Bits (count k)
local notation "L" => span k
local notation "r" => rounds k
local notation "T₀" => sets k

def Bound (b : ℕ) (δ : ℝ) :=
  ∀ {T : Finset Rows} [Nonempty T] {J : Type} [Fintype J] {h : ℕ},
  Plenty k T h (Fintype.card J) →
  ∀ (tag : Ks → Rows → J) (a : Ks → J → Layout) (z : Ks → J → Y) (F : Ks → J → offer),
    (∀ t j, Mixture wire (F t j) b) →
      (𝔼 A : T, 𝔼 s, gap k (a (FreshSphere.flip s A.val) (tag s A.val)) s
        (FreshSphere.flip s A.val) (z (FreshSphere.flip s A.val) (tag s A.val))
        (F (FreshSphere.flip s A.val) (tag s A.val))) ≤ δ

theorem uniform (hl : regular) (P : Polynomial ℕ) :
    ∃ δ : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (δ i)) ∧
      ∀ i, Bound i (P.eval i) (δ i) := by
  obtain ⟨ε,he,hc⟩ := LabeledProjection.family hl P
  exact ⟨_,IntervalFifteen.price_small he,fun i _ _ _ _ _ ht tag a z F hf ↦
    average i ht tag a z F (fun t j ↦ hc i _ (hf t j))⟩

noncomputable def rate (a : Layout) (D : offer) (A : Rows) :=
  𝔼 s, IntervalDepth.observe k µ D s (product k a (FreshSphere.flip s A) s)

noncomputable def bias (a : Layout) (D : offer) (A : Rows) :=
  𝔼 s, gap k a s (FreshSphere.flip s A) 0 D

theorem original (a : Layout) (D : offer) : rate k a D ∅ = score realView D := by
  simp only [rate,IntervalDepth.real_law,IntervalDepth.real_signal]
  refine Finset.expect_congr rfl fun s _ ↦ ?_
  rw [show FreshSphere.flip s ∅ = s by funext i; simp [FreshSphere.flip],genuine]

theorem reference (a : Layout) (D : offer) (A : Rows) :
    |rate k a D A - score fair D| ≤ bias k a D A := by
  rw [rate,← Finset.expect_const (ι := Ks) Finset.univ_nonempty (score fair D),
    ← Finset.expect_sub_distrib]
  simp only [bias,gap,add_zero]
  exact Finset.abs_expect_le _ _

theorem spherical {b : ℕ} {δ : ℝ} (hb : Bound k b δ) (hr : 1 ≤ r) (hs : m ≤ L)
    (a : Layout) {D : offer} (hf : Mixture wire D b) :
    (𝔼 A ∈ T₀, bias k a D A) ≤ δ := by
  have hn : Nonempty ↥T₀ := by
    rw [Finset.nonempty_coe_sort,← Finset.card_pos]
    exact lt_of_lt_of_le (by positivity) (many k hr hs)
  rw [ActiveSet.subtype_mean]
  exact hb (enough k hr hs (l := Fintype.card Unit) (by
    rw [Fintype.card_unit]; exact Nat.one_le_pow _ _ (by omega)))
      (fun _ _ ↦ ()) (fun _ _ ↦ a) (fun _ _ ↦ 0) (fun _ _ ↦ D) (fun _ _ ↦ hf)

noncomputable def difference (a : Layout) (D : offer) :=
  |rate k a D ∅ - 𝔼 A ∈ T₀, rate k a D A|

theorem compare {b : ℕ} {δ : ℝ} (hb : Bound k b δ) (hr : 1 ≤ r) (hs : m ≤ L)
    (a : Layout) {D : offer} (hf : Mixture wire D b) :
    |(adv) D - difference k a D| ≤ IntervalTriangle.baseline k D + δ := by
  have hn := Finset.card_pos.mp (lt_of_lt_of_le (by positivity) (many k hr hs))
  have hp : |(𝔼 A ∈ T₀, rate k a D A) - score fair D| ≤ δ := by
    conv_lhs => rw [← Finset.expect_const hn (score fair D),← Finset.expect_sub_distrib]
    exact (Finset.abs_expect_le _ _).trans ((Finset.expect_le_expect
      (fun A _ ↦ reference k a D A)).trans (spherical k hb hr hs a hf))
  rw [difference,original]
  unfold advantage score
  refine (abs_abs_sub_abs_le _ _).trans ?_
  rw [sub_sub_sub_cancel_left,abs_sub_comm]
  exact (abs_sub_le _ (score fair D) _).trans
    (add_le_add (le_refl (IntervalTriangle.baseline k D)) ((abs_sub_comm _ _).le.trans hp))

end

section
local notation "regular" => OuterLWE.Secure FreeSet.index aux
abbrev Choices := ∀ i, Bits (count i)

theorem comparison (hl : regular) (a : Choices) (P : Polynomial ℕ)
    (F : Observers) (hf : Small F P) :
    DigitSlice.Secure noise F ↔
      negligible (fun i ↦ ENNReal.ofReal (difference i (a i) (F i))) := by
  obtain ⟨δ,hd,hc⟩ := uniform hl P
  refine ActiveSet.negligible_iff
    (negligible_ofReal_add (IntervalTriangle.zero_private hl P F hf) hd) ?_
  filter_upwards [FreeSet.ready,FreeSet.sparsity 1] with i hi hs
  exact compare i (hc i) hi.2.1 (by simpa using hs) _ (hf i)

theorem full_iff (hl : regular) (a : Choices) : Full ↔
    ∀ (P : Polynomial ℕ) (F : Observers), Small F P →
      negligible (fun i ↦ ENNReal.ofReal (difference i (a i) (F i))) :=
  ⟨fun h P F hf ↦ (comparison hl a P F hf).mp (h P F hf),
    fun h P F hf ↦ (comparison hl a P F hf).mpr (h P F hf)⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.StoredStar
