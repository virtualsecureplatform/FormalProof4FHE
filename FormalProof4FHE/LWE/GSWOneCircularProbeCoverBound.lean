import FormalProof4FHE.LWE.GSWOneCircularProbeGatesBound

/-! # Local tests on two sets of internal product digits -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ProbeCover
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open Finset
open MaskWave WaveEnergy
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)
open ResponseWave (moved)
open BlockWave (Implements)
open ProbeGates (Quiet output bounded quiet_move quiet_cross pair_eq pair_gates implements)
open BlockWave (prepared phase level Paid Close)
open IntervalBits (band)

section

variable (k : ℕ)
local notation "W" => width k
local notation "M" => count k
local notation "Body" => (Fin (count k) → ZMod (modulus k))
local notation "target" => stamp (native k) (publicSamples k)
local notation "iid" => ProbComp.sampleIID (count k) (fresh k)
local notation "S" => StoredParity.Circuit.wires k
local notation "Fn" => HelperEntropy.Observation k → ℝ
local notation "Col" => Fin (count k)
local notation "Rows" => Finset (Fin (dimension k))
local notation "D" => dimension (atRoot k)
local notation "Sig" => StoredParity.Circuit.View k → Bool
local notation "N" => dimension k
local notation "P" => publicSamples k
local notation "idealView" => GSWOneCircular.ideal (native k) N P
local notation "realView" => GSWOneCircular.real (native k) N P (fresh k)

/-! ## A local test may ignore one small set of control mask digits -/

/-- Each control position is free to use its own set of mask rows. -/
def Omits (F : Fn) :=
  ∃ T : Rows, D ≤ T.card ∧ ∀ i v, level k T i ≤ v → v < W →
    ∃ U : Rows, band k ≤ U.card ∧ Quiet k i v U F

noncomputable def price (δ : ℝ) := 4*M*W*Real.sqrt ((1/2:ℝ)^band k) + δ

theorem simple {p : Polynomial ℕ} {δ : ℝ} (hp : Paid k p δ) (hδ : 0 ≤ δ)
    {F : Fn} (hf : Implements k p F) (hb : Bounded F) (h : Omits k F) :
    Close k F (price k δ) := by
  obtain ⟨T,ht,hh⟩ := h
  refine BlockWave.compare k ht hp hδ hf (Real.sqrt_nonneg _) ?_
  intro i v hi hv
  obtain ⟨U,hu,he⟩ := hh i v hi hv
  refine ⟨U,fun y ↦ insensitive ?_ (quiet_move k he y) _ hu⟩
  apply NoisyWave.bounded
  exact fun _ ↦ hb _

theorem cross_omits {F : Fn} (h : Omits k F) (j : Col) {t : ℕ} (ht : t < W)
    (A B : Rows) : Omits k (WaveEnergy.cross j t F A B) := by
  obtain ⟨T,ht',hh⟩ := h
  refine ⟨T,ht',fun i v hi hv ↦ ?_⟩
  obtain ⟨U,hu,he⟩ := hh i v hi hv
  exact ⟨U,hu,quiet_cross k he hv j ht A B⟩

/-- The comparison uses the ordinary LWE bound for two copies.
The control block ignored by the local test can contain the probe. -/
theorem one {p : Polynomial ℕ} {δ : ℝ} (hp : Paid k p δ) (hδ : 0 ≤ δ)
    {b : ℕ} (hb : ProbeGates.cost k b ≤ p.eval k)
    {f : Sig} (hf : Builds S {f} b) (h : Omits k (output k f))
    {U : Rows} (hu : band k ≤ U.card) (j : Col) {t : ℕ} (ht : t < W) (y : Body) :
    expectation iid (fun e ↦ mass (phase k target) U j t (moved (moved (output k f) y) e)) ≤
      Real.sqrt (price k δ + (1/2:ℝ)^band k) := by
  refine NoisyWave.estimate iid (fun _ ↦ bounded k f _) hu ?_
  intro A _ B _
  have he := implements k (pair_gates k hf j ht A B) hb
  rw [pair_eq] at he
  exact simple k hp hδ he ((bounded k f).cross_bound j t A B) (cross_omits k h j ht A B) y

/-! ## A choice of efficient tests after seeing the entire key -/

/-- The choice can use all inputs. Its value must continue to work
under every subset of the specified bit flips. -/
inductive Menu (b : ℕ) (j : Col) (t : ℕ) (U : Rows) : ℕ → (Fn) → Prop where
  | choose {r : ℕ} {F : Fn} (H : Finset (Sig)) (hr : H.card ≤ r)
      (hg : ∀ f ∈ H, Builds S {f} b ∧ Omits k (output k f))
      (he : ∀ X, ∃ f ∈ H, ∀ V ∈ U.powerset, F (act j t V X) = output k f (act j t V X)) :
      Menu b j t U r F
  | sum {r s : ℕ} {F G : Fn} : Menu b j t U r F → Menu b j t U s G →
      Menu b j t U (r+s) (fun X ↦ F X + G X)

def Local (b r : ℕ) (F : Fn) :=
  ∃ T : Rows, D ≤ T.card ∧ ∀ j t, level k T j ≤ t → t < W →
    ∃ U : Rows, band k ≤ U.card ∧ Menu k b j t U r F

noncomputable def loss (r : ℕ) (δ : ℝ) :=
  4*M*W*(r*Real.sqrt (price k δ + (1/2:ℝ)^band k)) + δ

theorem menu {p : Polynomial ℕ} {δ : ℝ} (hp : Paid k p δ) (hδ : 0 ≤ δ)
    {b r : ℕ} (hb : ProbeGates.cost k b ≤ p.eval k)
    {U : Rows} (hu : band k ≤ U.card) {j : Col} {t : ℕ} (hv : t < W) {F : Fn}
    (h : Menu k b j t U r F) (y : Body) :
    mass (phase k target) U j t (prepared k F y) ≤
      r * Real.sqrt (price k δ + (1/2:ℝ)^band k) := by
  induction h with
  | @choose r F H hr hg he =>
    let G := fun f ↦ moved (output k f) y
    have hc : Covers U j t (H.image G) (moved F y) := by
      intro X
      obtain ⟨f,hf',hz⟩ := he (X.1,X.2+y)
      exact ⟨G f,mem_image_of_mem G hf',fun V hV ↦ hz V hV⟩
    refine NoisyWave.cost iid hc (card_image_le.trans hr) (Real.sqrt_nonneg _) ?_
    intro g hp'
    obtain ⟨f,hf',rfl⟩ := mem_image.mp hp'
    exact one k hp hδ hb (hg f hf').1 (hg f hf').2 hu j hv y
  | @sum r s F G _ _ ih ig =>
    rw [Nat.cast_add,add_mul]
    refine le_trans ?_ (add_le_add ih ig)
    simp only [mass,← expect_add_distrib]
    refine expect_le_expect fun u _ ↦ expect_le_expect fun A _ ↦ ?_
    simp only [corr,prepared,NoisyWave.smear,moved,expectation_add,mul_add,expect_add_distrib]
    exact abs_add_le _ _

theorem finite {p : Polynomial ℕ} {δ : ℝ} (hp : Paid k p δ) (hδ : 0 ≤ δ)
    {b r : ℕ} (hb : ProbeGates.cost k b ≤ p.eval k)
    {F : Fn} (hf : Implements k p F) (h : Local k b r F) :
    Close k F (loss k r δ) := by
  obtain ⟨T,ht,ha⟩ := h
  refine BlockWave.compare k ht hp hδ hf (mul_nonneg (Nat.cast_nonneg _)
    (Real.sqrt_nonneg _)) ?_
  intro j t hj hv
  obtain ⟨U,hu,h⟩ := ha j t hj hv
  exact ⟨U,menu k hp hδ hb hu hv h⟩

theorem game {p : Polynomial ℕ} {δ : ℝ} (hp : Paid k p δ) (hδ : 0 ≤ δ)
    {b r : ℕ} (hb : ProbeGates.cost k b ≤ p.eval k)
    {f : Sig} (hf : Builds S {f} b) (h : Local k b r (output k f)) :
    |score realView (fun x ↦ pure (f x)) - score idealView (fun x ↦ pure (f x))| ≤
      loss k r δ :=
  BlockWave.game k (finite k hp hδ hb
    (implements k hf ((by unfold ProbeGates.cost; omega : b ≤ ProbeGates.cost k b).trans hb)) h)

end

end FormalProof4FHE.LWE.GSWOneCircular.ProbeCover
