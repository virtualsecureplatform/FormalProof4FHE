import FormalProof4FHE.LWE.GSWOneCircularPairedShiftProducts

/-! # One paired translation and all-degrees interval security -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.PairedShift
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open TFHE.NoiseBounds
open ActiveSet (Full)
open OuterLWE (value)
open IntervalCover (noise)
open FreeSet (aux)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open NativeShift (shifted shifted_gates)
open IntervalCover.Circuit.Gates.Decode (queryPoly)

open SecretFilter (translated)

/-! ## Applying the interval projection after paired changes -/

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

open OuterLWE (Close)
open IntervalFifteen (price center)

theorem centers (hk : FreeSet.Ready k) (f : offer) {ε : ℝ} (hc : Close k µ f D₀ ε)
    {δ : ℝ} (hd : 0 ≤ δ) (ht : Tests k f δ) :
    |score realView f - score idealView f| ≤ SecretFilter.cost k δ + price k ε := by
  let T := (Finset.univ : Rows).powersetCard m
  have hT : (k+1)^m ≤ T.card := by
    rw [show T = Finset.univ.powersetCard m by rfl,
      Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin]
    have hb := FreeSet.enough k hk.2.2
    rw [Nat.mul_comm] at hb
    apply FreshSphere.choose_lower
    have := Nat.mul_le_mul_left m (Nat.succ_pos k)
    apply Nat.le_sub_of_add_le
    nlinarith
  have hx (A : Rows) (ha : A ∈ T) : A.card = m := (Finset.mem_powersetCard.mp ha).2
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
    have he := FreeSet.energy k («S» := T) t (fun _ hx' ↦ hx _ hx')
      ((FreeSet.capacity k hk.2.1).trans hT)
    exact ProjectedBatch.translated_bound k µ _ _ he _ hc (fun _ ↦ center k t)
  refine le_trans ?_ (add_le_add le_rfl hh)
  rw [← Finset.expect_const (ι := T) Finset.univ_nonempty (SecretFilter.cost k δ),← Finset.expect_add_distrib]
  refine Finset.le_expect Finset.univ_nonempty fun A _ ↦ ?_
  rw [← hm]
  refine (abs_sub_le r (𝔼 s, G s A) v).trans (add_le_add
    (comparison k f (hx A A.property) hd ht) ?_)
  have ht := Finset.abs_expect_le (Finset.univ : Finset Ks) (fun s ↦ G s A - v)
  rwa [Finset.expect_sub_distrib,Finset.expect_const Finset.univ_nonempty] at ht

theorem circuit (hk : FreeSet.Ready k) {F : offer} {P : Polynomial ℕ}
    (hf : Mixture S F (P.eval k)) {ε : ℝ}
    (hc : ∀ f : view → Bool, Builds S {f} (P.eval k) → Close k µ (pureD f) D₀ ε)
    {δ : ℝ} (hd : 0 ≤ δ)
    (ht : ∀ f : view → Bool, Builds S {f} (P.eval k) → Tests k (pureD f) δ) :
    |score realView F - score idealView F| ≤ SecretFilter.cost k δ + price k ε := by
  let _ : Fintype (view) := Fintype.ofEquiv _ (encoding g N pub).symm
  obtain ⟨f,hb,hg⟩ := Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.fix _ hf realView idealView
  exact hg.trans (centers k hk _ (hc f hb) hd (ht f hb))

end

/-! ## Equivalence to a single product translation on the full interval key -/

section

variable (k : ℕ)
local notation "offer" => ViewObserver k
local notation "realView" => GSWOneCircular.real (native k) (dimension k) (publicSamples k) (noise k)

def Single (F : offer) (δ : ℝ) := ∀ i j, i < j →
  |score realView F - translated k F (0,pulse k i j)| ≤ δ

theorem shifts {F : offer} {δ : ℝ} (ht : ∀ z, Single k (shifted k F z) δ) : Tests k F δ := by
  intro i j hij z
  have hh := ht z i j hij
  rw [SecretFilter.shift_twice,add_comm] at hh
  exact hh

end
local notation "regular" => OuterLWE.Secure FreeSet.index aux

def One := ∀ P : Polynomial ℕ,
  ∃ δ : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (δ i)) ∧
    ∀ᶠ i in atTop, 0 ≤ δ i ∧
      ∀ F : ViewObserver i, Mixture (StoredParity.Circuit.wires i) F (P.eval i) → Single i F (δ i)

theorem necessary (hl : regular) (hs : Full) : One := by
  have hu := SecretFilter.uniform_real hl hs
  intro P
  obtain ⟨ε,he,ht⟩ := hu P
  obtain ⟨γ,hg,hv⟩ := hu (queryPoly P)
  refine ⟨_,negligible_ofReal_add he hg,Eventually.of_forall fun i ↦
    ⟨add_nonneg (ht i).1 (hv i).1,?_⟩⟩
  intro F hf x y _
  exact (SecretFilter.triangle i F _).trans (add_le_add ((ht i).2 F hf)
    ((hv i).2 _ (shifted_gates i P F hf _)))

theorem sufficient (hl : regular) (hs : One) : Full := by
  intro P F hf
  obtain ⟨δ,hd,ht⟩ := hs (queryPoly P)
  obtain ⟨ε,he,hc⟩ := OuterLWE.family hl P
  have hp := IntervalFifteen.price_small he
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add
    (negligible_ofReal_add (SecretFilter.cost_small hd) hp) hp)
  filter_upwards [FreeSet.ready,ht] with i hi hu
  have hz := ActiveSet.zero_score i hi _ P (hf i) (hc i)
  have hr := circuit i hi (P := P) (hf i) (hc i) hu.1
    (fun f h ↦ shifts i (fun z ↦ hu.2 _ (shifted_gates i P _ (SecretFilter.deterministic i f h) z)))
  exact ENNReal.ofReal_le_ofReal ((abs_sub_le _ _ _).trans
    (add_le_add hr ((abs_sub_comm _ _).le.trans hz)))

theorem full_iff (hl : regular) : Full ↔ One := ⟨necessary hl,sufficient hl⟩

end FormalProof4FHE.LWE.GSWOneCircular.PairedShift
