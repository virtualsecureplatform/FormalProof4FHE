import FormalProof4FHE.LWE.GSWOneCircularLayerBudgetSpace

/-! # Security under a shared bound for Boolean layers and adaptive binary queries -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.LayerBudget
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open IntervalCover (noise)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open Tangent.Clique.Direct.Flip.Original (size)
open LayerQueries (Reader SignalsAt)
open MaskLayers (digits)
open FreeSet (aux)
open PrecisionBudget (span)
open FreeSet (rounds)
open DigitSlice (Observers)

/-! ## One negligible rate for all admissible combinations of depth and degree -/

section

variable {d m a t r c v b j n u : ℕ}
variable (k : ℕ)
local notation "N" => dimension k
local notation "L" => span k
local notation "R" => rounds k
local notation "B" => digits k
local notation "w" => width (FreeSet.index k)
local notation "offer" => ViewObserver k

open FiberProbe (Within)

noncomputable def price (k M : ℕ) :=
  (M:ℝ) * ((1/2:ℝ)^width (FreeSet.index k) + MaskLayers.corr k M +
    (dimension k:ℝ) * (1/2:ℝ)^width (FreeSet.index k))

theorem positive (M : ℕ) : 0 ≤ price k M := by
  unfold price
  have := MaskLayers.positive k M
  positivity

theorem small (P : Polynomial ℕ) :
    negligible (fun i ↦ ENNReal.ofReal (price i (P.eval i))) := by
  have hh : negligible (fun i ↦ ENNReal.ofReal
      ((dimension i:ℝ) * (1/2:ℝ)^width (FreeSet.index i))) := by
    simpa only [Tangent.Clique.Direct.Flip.Original.size_eq] using! scaled size FreeSet.decay
  exact scaled P (negligible_ofReal_add
    (negligible_ofReal_add FreeSet.decay (MaskLayers.corr_negligible P)) hh)

theorem bound {M : ℕ} (hm : m ≤ M) (hc : c ≤ M) (hu : u ≤ N)
    (hd : d ≤ MaskLayers.depth k) (ha : w ≤ r*a) :
    (c:ℝ) * RepeatedSwitch.cost u m d w r a ≤ price k M := by
  unfold RepeatedSwitch.cost price
  refine mul_le_mul (by exact_mod_cast hc) ?_ (by positivity) (by positivity)
  refine add_le_add (add_le_add (pow_le_pow_of_le_one (by norm_num) (by norm_num) ha) ?_)
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hu) (by positivity))
  refine le_trans ?_ (MaskLayers.estimate k M hd)
  unfold SharedLayers.cost
  exact le_add_of_le_of_nonneg
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr hm) (by positivity)) (by positivity)) (by positivity)

theorem monotone {F : offer} {ε η : ℝ} (hf : Within F ε) (he : ε ≤ η) : Within F η := by
  obtain ⟨n,u,hx₀,r,b,hs,hd⟩ := hf
  refine ⟨n,u,hx₀,r,b,hs,?_⟩
  intro ι wi
  obtain ⟨I,hI,hi,σ,hσ,hp,hx⟩ := hd ι wi
  refine ⟨I,hI,hi,σ,hσ,hp,fun X ↦ ?_⟩
  obtain ⟨J,hj,ha⟩ := hx X
  exact ⟨J,hj,ha.trans he⟩

def Covered (k M : ℕ) (F : ViewObserver k) :=
  ∃ (W : Set (StoredParity.Circuit.View k → Bool)) (m d c v b : ℕ),
    m ≤ M ∧ c ≤ M ∧ Plan k d v b ∧
    SignalsAt k (width (FreeSet.index k)) W ∧ Reader W m d c v b F

theorem covered {M : ℕ} {F : offer} (hr : 1 ≤ R) (hf : Covered k M F) :
    Within F (price k M) := by
  obtain ⟨W,m,d,c,v,b,hm,hc,⟨a,r,j,hv,ha,hb,hs⟩,hw,hf⟩ := hf
  have ht := fits k hr hv hb hs
  have hd : d+a+4 ≤ 5*L/B :=
    (Nat.le_div_iff_mul_le (by unfold digits; omega)).mpr (by omega)
  refine monotone k (LayerQueries.within hw hf ht) ?_
  exact bound k hm hc (ht.1.1.trans ht.1.2.1) (by unfold MaskLayers.depth; omega) ha

end

/-! ## Security of shared Boolean layers followed by adaptive binary polynomials -/

section

/-- All size bounds refer to the outer index, including the ordinary
binary-secret LWE assumption and the size of the stored observer. -/
theorem uniform (hl : OuterLWE.Secure FreeSet.index aux) (P Q : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ F : ViewObserver i, Mixture (wires i) F (P.eval i) →
        Covered i (Q.eval i) F →
        IntervalFifteen.bias i (stamp (native i) (publicSamples i)) F +
          IntervalFifteen.bias i 0 F ≤ ε i := by
  obtain ⟨ε,he,hh⟩ := FiberProbe.uniform_rate hl P (small Q)
  refine ⟨ε,he,?_⟩
  filter_upwards [FreeSet.ready] with i hi
  exact fun F hf hc ↦ hh i (positive i _) F hf (covered i hi.2.1 hc)

theorem secure (hl : OuterLWE.Secure FreeSet.index aux) (P Q : Polynomial ℕ)
    (F : Observers) (hf : Small F P) (hc : ∀ᶠ i in atTop, Covered i (Q.eval i) (F i)) :
    DigitSlice.Secure noise F := by
  obtain ⟨ε,he,hh⟩ := uniform hl P Q
  refine negligible_of_eventuallyLE ?_ he
  filter_upwards [hh,hc] with i hi h
  exact ENNReal.ofReal_le_ofReal ((IntervalFifteen.compare i (F i)).trans (hi _ (hf i) h))

theorem family (hl : OuterLWE.Secure FreeSet.index aux) :
    Operational.Reusable noise ∧
    ∀ (P Q : Polynomial ℕ) (F : Observers), Small F P →
      (∀ᶠ i in atTop, Covered i (Q.eval i) (F i)) → DigitSlice.Secure noise F :=
  ⟨Operational.interval_correct,secure hl⟩

section

variable {k m d c v b M : ℕ} {F : ViewObserver k}

theorem stored (hr : 1 ≤ rounds k) (hp : Plan k d v b) (hm : m ≤ M) (hc : c ≤ M)
    (hf : Reader (wires k) m d c v b F) : Covered k M F :=
  ⟨_,m,d,c,v,b,hm,hc,hp,LayerQueries.wires (MaskLayers.range k hr).1,hf⟩

theorem features {B : ℕ} (hr : 1 ≤ rounds k) (hp : Plan k d v b) (hm : m ≤ M) (hc : c ≤ M)
    (hf : Reader (NativeShift.features k B) m d c v b F) : Covered k M F :=
  ⟨_,m,d,c,v,b,hm,hc,hp,LayerQueries.features (MaskLayers.range k hr).1 _,hf⟩

end

end

end FormalProof4FHE.LWE.GSWOneCircular.LayerBudget
