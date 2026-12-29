import FormalProof4FHE.LWE.GSWOneCircularSecretFilterColumns

/-! # Averaging over admissible position sets with polynomial loss -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.SecretFilter
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open TFHE.NoiseBounds
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow)
open NativeParity (offset)
open ActiveSet (Full)
open IntervalDepth (observe)
open OuterLWE (value)
open IntervalCover (noise)
open FreeSet (aux)
open IntervalBits (loss)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open NativeShift (shifted shifted_gates shift_ideal)
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)
open IntervalDepth (real_law real_signal)

/-! ## Averaging over admissible sets for one observer -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "view" => StoredParity.Circuit.View k
local notation "g" => native k
local notation "pub" => publicSamples k
local notation "Rows" => Finset (Fin (dimension k))
local notation "pureD" f:arg => fun X ↦ (pure (f X) : ProbComp Bool)
local notation "µ" => noise k
local notation "idealView" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "realView" => GSWOneCircular.real (native k) (dimension k) (publicSamples k) (noise k)

local notation "m" => FreeSet.amount k

local notation "S" => StoredParity.Circuit.wires k
local notation "D₀" => aux k
open IntervalFifteen (price center)
open OuterLWE (Close)

def Many (f : offer) (δ : ℝ) :=
  ∃ T : Finset Rows, (k+1)^m ≤ T.card ∧ ∀ A ∈ T, A.card = m ∧ Tests k f A δ

theorem centers (hk : FreeSet.Ready k) (f : offer) {ε : ℝ} (hc : Close k µ f D₀ ε)
    {δ : ℝ} (hd : 0 ≤ δ) (ht : Many k f δ) :
    |score realView f - score idealView f| ≤ cost k δ + price k ε := by
  obtain ⟨T,hT,hx⟩ := ht
  let _ : Nonempty T := (Finset.card_pos.mp (lt_of_lt_of_le (by positivity) hT)).to_subtype
  let v := score idealView f
  let r := score realView f
  let G (s : Ks) (A : T) := value k µ f s (center k (FreeSet.move A.val s))
  let H (t : Ks) (A : T) := |value k µ f (FreeSet.move A.val t) (center k t) - v|
  have hm (A : T) : (𝔼 s, |G s A - v|) = 𝔼 t, H t A := by
    symm
    refine Fintype.expect_equiv (FreeSet.move A.val) _ _ fun t ↦ ?_
    have he : FreeSet.move A.val (FreeSet.move A.val t) = t := (FreeSet.move A.val).symm_apply_apply t
    simp only [G,H,he]
  have hh : (𝔼 A, 𝔼 t, H t A) ≤ price k ε := by
    rw [Finset.expect_comm]
    refine Finset.expect_le Finset.univ_nonempty fun t _ ↦ ?_
    have he := FreeSet.energy k («S» := T) t (fun _ hx' ↦ (hx _ hx').1)
      ((FreeSet.capacity k hk.2.1).trans hT)
    exact ProjectedBatch.translated_bound k µ _ _ he _ hc (fun _ ↦ center k t)
  refine le_trans ?_ (add_le_add le_rfl hh)
  rw [← Finset.expect_const (ι := T) Finset.univ_nonempty (cost k δ),← Finset.expect_add_distrib]
  refine Finset.le_expect Finset.univ_nonempty fun A _ ↦ ?_
  rw [← hm]
  refine (abs_sub_le r (𝔼 s, G s A) v).trans (add_le_add
    (comparison k f (hx A A.property).1 hd (hx A A.property).2) ?_)
  have ht := Finset.abs_expect_le (Finset.univ : Finset Ks) (fun s ↦ G s A - v)
  rwa [Finset.expect_sub_distrib,Finset.expect_const Finset.univ_nonempty] at ht

theorem circuit (hk : FreeSet.Ready k) {F : offer} {P : Polynomial ℕ}
    (hf : Mixture S F (P.eval k)) {ε : ℝ}
    (hc : ∀ f : view → Bool, Builds S {f} (P.eval k) → Close k µ (pureD f) D₀ ε)
    {δ : ℝ} (hd : 0 ≤ δ)
    (ht : ∀ f : view → Bool, Builds S {f} (P.eval k) → Many k (pureD f) δ) :
    |score realView F - score idealView F| ≤ cost k δ + price k ε := by
  let _ : Fintype (view) := Fintype.ofEquiv _ (encoding g N pub).symm
  obtain ⟨f,hb,hg⟩ := Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.fix _ hf realView idealView
  exact hg.trans (centers k hk _ (hc f hb) hd (ht f hb))

end

/-! ## Polynomial loss for the single response criterion -/

section

variable (k : ℕ)
local notation "W" => width k
local notation "offer" => ViewObserver k

local notation "m" => FreeSet.amount k

open IntervalFifteen (price center)
open OuterLWE (Close)

theorem all (hk : FreeSet.Ready k) (f : offer) {δ : ℝ} (ht : Tests k f Finset.univ δ) :
    Many k f δ := by
  refine ⟨Finset.univ.powersetCard m,?_,?_⟩
  · rw [Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin]
    have hb := FreeSet.enough k hk.2.2
    rw [Nat.mul_comm] at hb
    apply FreshSphere.choose_lower
    have := Nat.mul_le_mul_left m (Nat.succ_pos k)
    apply Nat.le_sub_of_add_le
    nlinarith
  intro A ha
  exact ⟨(Finset.mem_powersetCard.mp ha).2,fun i j l _ _ ↦
    ht i j l (Finset.mem_univ i) (Finset.mem_univ j)⟩

theorem multiplier (hk : FreeSet.Ready k) :
    (2:ℝ)^m * ((m:ℝ)^2 * W) ≤ ((k:ℝ)+1)^5 := by
  have h : 2^m ≤ k+1 := (Nat.pow_le_pow_right (by decide) hk.2.2).trans
    (Nat.pow_log_le_self _ (Nat.succ_ne_zero _))
  have hu : m ≤ k+1 := hk.2.2.trans (Nat.log_lt_self 2 (Nat.succ_ne_zero _)).le
  have ht : 2^m * (m^2 * W) ≤ (k+1)^5 := by
    refine (Nat.mul_le_mul h (Nat.mul_le_mul_right W (Nat.pow_le_pow_left hu 2))).trans ?_
    change (k+1)*((k+1)^2*(k+1)^2) ≤ (k+1)^5
    exact le_of_eq (by ring)
  exact_mod_cast ht

end

local notation "regular" => OuterLWE.Secure FreeSet.index aux

theorem cost_small {δ : ℕ → ℝ} (hd : negligible (fun i ↦ ENNReal.ofReal (δ i))) :
    negligible (fun i ↦ ENNReal.ofReal (cost i (δ i))) := by
  have hn : negligible (fun i ↦ ENNReal.ofReal
      (max (δ i) (loss i (width (FreeSet.index i))))) := by
    refine negligible_of_le ?_ (negligible_add hd ActiveProducts.loss_small)
    intro i
    rw [ENNReal.ofReal_max,Pi.add_apply]
    exact max_le (le_add_right le_rfl) (le_add_left le_rfl)
  refine negligible_of_eventuallyLE ?_ (scaled ((Polynomial.X+1)^5) hn)
  filter_upwards [FreeSet.ready] with i hi
  unfold cost
  rw [← mul_assoc,Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one,
    Nat.cast_pow,Nat.cast_add,Nat.cast_one,ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (show 0 ≤ ((i:ℝ)+1)^5 by positivity)]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (multiplier i hi)) _

def Local := ∀ P : Polynomial ℕ,
  ∃ δ : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (δ i)) ∧
    ∀ᶠ i in atTop, 0 ≤ δ i ∧
      ∀ f : StoredParity.Circuit.View i → Bool, Builds (StoredParity.Circuit.wires i) {f}
        (P.eval i) → Many i (fun X ↦ pure (f X)) (δ i)

theorem sufficient (hl : regular) (h : Local) : Full := by
  intro P F hf
  obtain ⟨δ,hd,ht⟩ := h P
  obtain ⟨ε,he,hc⟩ := OuterLWE.family hl P
  have hp := IntervalFifteen.price_small he
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add
    (negligible_ofReal_add (cost_small hd) hp) hp)
  filter_upwards [FreeSet.ready,ht] with i hi hu
  have hz := ActiveSet.zero_score i hi _ P (hf i) (hc i)
  have hr := circuit i hi (P := P) (hf i) (hc i) hu.1 hu.2
  exact ENNReal.ofReal_le_ofReal ((abs_sub_le _ _ _).trans
    (add_le_add hr ((abs_sub_comm _ _).le.trans hz)))

end FormalProof4FHE.LWE.GSWOneCircular.SecretFilter
