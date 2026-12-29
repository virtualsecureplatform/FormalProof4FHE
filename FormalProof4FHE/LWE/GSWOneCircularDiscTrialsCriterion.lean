import FormalProof4FHE.LWE.GSWOneCircularTrimRecordLimited

/-! # Trial bounds with a cap on the number of unreported vertices -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.DiscTrials
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open IntervalCover (noise)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open Tangent.Clique.Direct.Flip.Original (size)
open UniformCharge (raw)
open UniformCharge (independent original)
open SparseClique (supports)
open ExposedGroups (StableAt Records)

open CleanTrials (depth probe Comparison gap rate_bound valid failures restore)

open DigitSlice (Observers)
open FreeSet (aux)
open PrecisionBudget (span)
open PhaseTrials (Tests extend always first)
open DiscTangent (Supports Capped projectionError)
open LabeledProjection (Simulates)

/-! ## Independent trials with both size bounds -/

section
variable (k : ℕ) {n r : ℕ}
local notation "K" => (k+1)
local notation "N" => dimension k
local notation "offer" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k
local notation "fair" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "realView" => GSWOneCircular.real (native k) (dimension k) (publicSamples k) (noise k)
local notation "Cover" => HelperEntropy.Observation k → Finset (Fin (dimension k))
local notation "Dets" => Fin (dimension k) → ViewObserver k
local notation "Blocks" => supports (dimension k) n

theorem compare {b c t : ℕ} {ε w v : ℝ} (hu : ∀ F : offer, Mixture wire F c → Simulates k F ε)
    (he : 0 ≤ ε) (hu' : Supports k r w v n)
    {B : Cover} {D : Dets} (hb : Records k D B) (hc : Capped k w B)
    (hd : ∀ i, Mixture wire (D i) b)
    (hr : depth n b t ≤ c) :
    Comparison (raw k) (probe k (n := n) B) (Tests k n b B) t (DiscTangent.bound k r ε v) := by
  rintro j h f ⟨F,hf,hs,rfl⟩
  have hj : depth n b (j+1) ≤ depth n b t := by
    unfold depth
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _
  have hj' : depth n b j + n*(b+2) + 1 ≤ c := by
    unfold depth at hj hr ⊢
    rw [Nat.succ_mul] at hj
    omega
  rw [CleanTrials.identity]
  exact DiscTangent.stable k r hu' he hu hb hc hd hf hj' hs

theorem finite {b c t : ℕ} {ε w v : ℝ} (hu : ∀ F : offer, Mixture wire F c → Simulates k F ε)
    (he : 0 ≤ ε) (hu' : Supports k r w v n)
    {B : Cover} {D : Dets} {F : offer} (hb : Records k D B) (hc : Capped k w B)
    (hd : ∀ i, Mixture wire (D i) b) (hf : Mixture wire F b)
    (hs : ∀ j, StableAt k j B F) (hr : depth n b t ≤ c)
    {p q d : ℝ} (hq : 0 ≤ q) (hd' : 0 < d)
    (hh : (n:ℝ) ≤ (1 - q - p)*N) (ht : d ≤ t * q^n) :
    |score realView F - score fair F| ≤
      2 * (t * DiscTangent.bound k r ε v) + (1/d + failures k p B) := by
  have hn' : n ≤ N := by
    rw [Switch.Slice.Partial.Graph.Owners.Combined.Active.size_eq]
    have : K ≤ K^5 := Nat.le_self_pow (by decide) _
    have hn₀ := hu'.2.2.1.1
    omega
  have : Nonempty Blocks := by
    rw [Finset.nonempty_coe_sort,← Finset.card_pos,SparseClique.size]
    exact Nat.choose_pos hn'
  have hl := compare k hu he hu' hb hc hd hr
  have hv := valid k (n := n) B
  have he := restore (raw k) _ (extend k hb hd) hl hv (always k n b hs) (first k n hf hs)
    (fun _ ↦ ⟨ENNReal.toReal_nonneg,ENNReal.toReal_mono ENNReal.one_ne_top probOutput_le_one⟩)
  rw [gap,original,independent] at he
  refine he.trans (add_le_add le_rfl
    (CleanTrials.uniform _ hv t (fun x ↦ ((B x).card:ℝ) ≤ p*N) hd' ?_))
  exact fun x hx ↦ ht.trans (mul_le_mul_of_nonneg_left (rate_bound k hn' B x hq hh hx)
    (by positivity))

end

/-! ## Combining the trials with the zero-key branch -/

section

noncomputable def error (k r : ℕ) (ε : ℝ) :=
  2^r * PhaseTrials.error k (projectionError k ε)

theorem error_small (r : ℕ) {ε : ℕ → ℝ} (he : negligible (fun i ↦ ENNReal.ofReal (ε i))) :
    negligible (fun i ↦ ENNReal.ofReal (error i r (ε i))) := by
  have hp := PhaseTrials.error_small (DiscTangent.projectionError_small he)
  simpa only [error,Polynomial.eval_C,Nat.cast_pow,Nat.cast_ofNat]
    using scaled (Polynomial.C (2^r)) hp

theorem error_nonneg (k r : ℕ) {ε : ℝ} (he : 0 ≤ ε) : 0 ≤ error k r ε := by
  refine mul_nonneg (by positivity) (PhaseTrials.error_nonneg k ?_)
  unfold projectionError IntervalFifteen.price FreshEntropy.loss
  positivity

theorem split (k r : ℕ) (ε v : ℝ) :
    DiscTangent.bound k r ε v = error k r ε + PhaseTrials.factor k * (2^r*v) := by
  unfold DiscTangent.bound error
  ring

section
variable (k : ℕ) {n r : ℕ}
local notation "N" => dimension k
local notation "offer" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k
local notation "fair" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "realView" => GSWOneCircular.real (native k) (dimension k) (publicSamples k) (noise k)
local notation "adv" => advantage (native k) (dimension k) (publicSamples k) (noise k)

theorem priced {b c t : ℕ} {ε w v : ℝ} (hu : ∀ F : offer, Mixture wire F c → Simulates k F ε)
    (he : 0 ≤ ε) (hu' : Supports k r w v n)
    {l q d T ρ : ℝ} {F : offer} (hf : Mixture wire F b)
    (hb : TrimRecord.Limited k b l w ρ F) (hr : depth n b t ≤ c)
    (hq : 0 ≤ q) (hd' : 0 < d) (hh : (n:ℝ) ≤ (l-q)*N) (ht : d ≤ t * q^n)
    (hl : t * (2^r*v) ≤ 2/d) (hT : t ≤ T) :
    adv F / (PhaseTrials.factor k + 1) ≤
      5/d + (2*T * error k r ε + (max ρ 0 + IntervalTriangle.baseline k F)) := by
  obtain ⟨B,D,hg,hd,hc,hs,hρ⟩ := hb
  have hy := finite k hu he hu' hg hc hd hf (StableVertices.applicable k hs)
    hr (p := 1-l) hq hd' (by rwa [show 1-q-(1-l) = l-q by ring]) ht
  rw [split] at hy
  refine PhaseTrials.scaled_price hd' (Nat.cast_nonneg _) hT (PhaseTrials.positive k) hl
    (error_nonneg k r he) (by unfold IntervalTriangle.baseline; positivity) ?_
  change |score realView F -
    score (GSWOneCircular.zero (native k) N (publicSamples k) (noise k)) F| ≤ _
  rw [← add_assoc (1/d),← add_assoc]
  exact (abs_sub_le _ (score fair F) _).trans (add_le_add
    (hy.trans (add_le_add le_rfl (add_le_add le_rfl (hρ.trans (le_max_left _ _)))))
    (abs_sub_comm _ _).le)

end

end

/-! ## A sufficient choice of samples and trials -/

section

noncomputable def enlarged (P T : Polynomial ℕ) :=
  P + T * ((Polynomial.X+1)*(P+2)+2)

theorem circuit (P T : Polynomial ℕ) {k n t : ℕ} (hn : n ≤ k+1) (ht : t ≤ T.eval k) :
    depth n (P.eval k) t ≤ (enlarged P T).eval k := by
  simp only [enlarged,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one,
    Polynomial.eval_mul,Polynomial.eval_ofNat,depth]
  gcongr

def Feasible (r : ℕ) (w q : ℝ) :=
  ∀ z : ℕ, ∃ T : Polynomial ℕ, ∀ᶠ i in atTop,
    ∃ (n t : ℕ) (v : ℝ), Supports i r w v n ∧ t ≤ T.eval i ∧
      2^((z+3)*(span i+1)) ≤ t * q^n ∧
      t * (2^r*v) ≤ 2/2^((z+3)*(span i+1))

theorem criterion (hl : OuterLWE.Secure FreeSet.index aux) (P : Polynomial ℕ)
    (F : Observers) (hf : Small F P) {ρ : ℕ → ℝ}
    (hr : negligible (fun i ↦ ENNReal.ofReal (ρ i))) {p : ℝ}
    (h : ∀ᶠ i in atTop, StableVertices.BySize i (P.eval i) p (ρ i) (F i))
    {r : ℕ} {w l q : ℝ} (hq : 0 ≤ q) (hql : q < l) (hlw : l < w) (hp : p+l ≤ 1)
    (hs : Feasible r w q) : DigitSlice.Secure noise F := by
  choose T hT using hs
  let U := TrimRecord.budget P
  have ht := TrimRecord.prepare P F (hq.trans (hql.trans hlw).le) hlw hp h
  choose ε he hu using fun z ↦ LabeledProjection.family hl (enlarged U (T z))
  have hε (z i : ℕ) : 0 ≤ ε z i :=
    (abs_nonneg _).trans (hu z i _ (ShiftBounds.constant i true _) (fun _ ↦ true) 0)
  have hn (z : ℕ) := negligible_ofReal_add
    (scaled (2*T z) (error_small r (he z)))
    (negligible_ofReal_add
      (show negligible (fun i ↦ ENNReal.ofReal (max (ρ i) 0)) by simpa using hr)
      (IntervalTriangle.zero_private hl P F hf))
  refine PhaseTrials.recover ?_
  refine UniformCharge.criterion
    (fun i ↦ div_nonneg (abs_nonneg _) (by have := PhaseTrials.positive i; positivity)) _ ?_ hn ?_
  · intro z i
    have := error_nonneg i r (hε z i)
    unfold IntervalTriangle.baseline
    positivity
  intro z
  have h₀ := StableVertices.room (p := 1-l) (q := q) (by linarith)
  filter_upwards [ht,eventually_ge_atTop 2,h₀,hT z] with i hi hi' hsize hT'
  obtain ⟨n,t,v,hv,hc,hd,hlow⟩ := hT'
  rw [show 1-q-(1-l) = l-q by ring] at hsize
  have hh := (show (n:ℝ) ≤ i+1 by exact_mod_cast hv.2.2.1.1).trans hsize
  have ha := priced i (hu z i) (hε z i) hv
    (PhaseTangent.enlarge i (hf i) (TrimRecord.expand i P)) hi
    (circuit U (T z) hv.2.2.1.1 hc) hq (by positivity) hh hd hlow
    (show (t:ℝ) ≤ (T z).eval i by exact_mod_cast hc)
  refine ha.trans (add_le_add (PhaseVertices.target z i (by omega)) ?_)
  simp only [Polynomial.eval_mul,Polynomial.eval_ofNat,Nat.cast_mul,Nat.cast_ofNat,le_refl]

end

end FormalProof4FHE.LWE.GSWOneCircular.DiscTrials
