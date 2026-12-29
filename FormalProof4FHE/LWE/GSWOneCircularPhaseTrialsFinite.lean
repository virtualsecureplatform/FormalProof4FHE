import FormalProof4FHE.LWE.GSWOneCircularPhaseTangentSelection

/-! # Restoring both scores after repeated vertex trials -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.PhaseTrials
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
open UniformCharge (eval raw)
open UniformCharge (independent original)
open SparseClique (supports)
open ExposedGroups (StableAt Records)

open CleanTrials (depth quiet probe Extend Comparison gap rate_bound valid failures restore)

/-! ## Preserving all subset sizes through a sequence of trials -/

section
variable (k : ℕ) {n : ℕ}
local notation "offer" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k
local notation "Cover" => HelperEntropy.Observation k → Finset (Fin (dimension k))
local notation "Dets" => Fin (dimension k) → ViewObserver k

def Tests (n b : ℕ) (B : Cover) (r : ℕ) (f : HelperEntropy.Observation k → ℝ) :=
  ∃ F : offer, Mixture wire F (depth n b r) ∧ (∀ j, StableAt k j B F) ∧ f = eval k F

theorem extend {D : Dets} {B : Cover} (hm : Records k D B)
    {b : ℕ} (hd : ∀ i, Mixture wire (D i) b) :
    Extend (probe k (n := n) B) (Tests k n b B) := by
  rintro r f ⟨F,hf,hs,rfl⟩ A
  obtain ⟨G,hg,he⟩ := quiet k hm hd A.val
  rw [(Finset.mem_powersetCard.mp A.property).2] at hg
  let H := NativeOrbit.jointly F (StablePairs.inverse k G)
  have hh (x : HelperEntropy.Observation k) : eval k H x = eval k F x * (1 - probe k B A x) := by
    have ha : eval k H x = eval k F x * eval k (StablePairs.inverse k G) x :=
      NativeOrbit.agree _ _ _
    rw [ha,StablePairs.reverse,he,probe]
  refine ⟨H,?_,?_,funext (fun x ↦ (hh x).symm)⟩
  · have hj : depth n b (r+1) = depth n b r + (n*(b+2)+1) + 1 := by unfold depth; ring
    rw [hj]
    exact NativeOrbit.jointly_size hf (NativeReserve.invert hg)
  intro j T ht y x hy hu
  obtain ⟨h₁,h₂⟩ := hs j T ht y x hy hu
  exact ⟨by simp only [hh,probe,h₁,h₂],h₂⟩

theorem first (n : ℕ) {B : Cover} {F : offer} {b : ℕ} (hf : Mixture wire F b)
    (hs : ∀ j, StableAt k j B F) : Tests k n b B 0 (eval k F) :=
  ⟨F,by simpa [depth] using hf,hs,rfl⟩

theorem always (n : ℕ) {B : Cover} {F : offer} (b : ℕ)
    (hs : ∀ j, StableAt k j B F) : Tests k n b B 0 (fun _ ↦ 1) := by
  refine ⟨_,ShiftBounds.constant k true _,?_,?_⟩
  · intro j A ha y x he hu
    exact ⟨by simp [ShiftBounds.below,eval],(hs j A ha y x he hu).2⟩
  funext x
  simp [ShiftBounds.below,eval]

end

/-! ## Uniformly sampled records suffice for the genuine comparison -/

section
variable (k : ℕ) {n : ℕ}
local notation "K" => (k+1)
local notation "N" => dimension k
local notation "offer" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k
local notation "fair" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "realView" => GSWOneCircular.real (native k) (dimension k) (publicSamples k) (noise k)
local notation "Cover" => HelperEntropy.Observation k → Finset (Fin (dimension k))
local notation "Dets" => Fin (dimension k) → ViewObserver k
local notation "Blocks" => supports (dimension k) n

theorem compare {b c t : ℕ} {ε a : ℝ} (hu : PhaseGroups.Bound k c ε)
    (hk : PhaseBudget.Ready k a) (hn : PhaseBudget.Fits k n)
    {B : Cover} {D : Dets} (hb : Records k D B)
    (hd : ∀ i, Mixture wire (D i) b)
    (hr : depth n b t ≤ c) :
    Comparison (raw k) (probe k (n := n) B) (Tests k n b B) t (PhaseTangent.price k n a ε) := by
  rintro r h f ⟨F,hf,hs,rfl⟩
  have hj : depth n b (r+1) ≤ depth n b t := by
    unfold depth
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _
  have hj' : depth n b r + n*(b+2) + 1 ≤ c := by
    unfold depth at hj hr ⊢
    rw [Nat.succ_mul] at hj
    omega
  rw [CleanTrials.identity]
  exact PhaseTangent.stable k hu hk hn hb hd hf hj' hs

theorem finite {b c t : ℕ} {ε a : ℝ} (hu : PhaseGroups.Bound k c ε)
    (hk : PhaseBudget.Ready k a) (hn : PhaseBudget.Fits k n)
    {B : Cover} {D : Dets} {F : offer} (hb : Records k D B)
    (hd : ∀ i, Mixture wire (D i) b) (hf : Mixture wire F b)
    (hs : ∀ j, StableAt k j B F) (hr : depth n b t ≤ c)
    {p q d : ℝ} (hq : 0 ≤ q) (hd' : 0 < d)
    (hh : (n:ℝ) ≤ (1 - q - p)*N) (ht : d ≤ t * q^n) :
    |score realView F - score fair F| ≤
      2 * (t * PhaseTangent.price k n a ε) + (1/d + failures k p B) := by
  have hn' : n ≤ N := by
    rw [Switch.Slice.Partial.Graph.Owners.Combined.Active.size_eq]
    have : K ≤ K^5 := Nat.le_self_pow (by decide) _
    have hn₀ := hn.1
    omega
  have : Nonempty Blocks := by
    rw [Finset.nonempty_coe_sort,← Finset.card_pos,SparseClique.size]
    exact Nat.choose_pos hn'
  have hl := compare k hu hk hn hb hd hr
  have hv := valid k (n := n) B
  have he := restore (raw k) _ (extend k hb hd) hl hv (always k n b hs) (first k n hf hs)
    (fun _ ↦ ⟨ENNReal.toReal_nonneg,ENNReal.toReal_mono ENNReal.one_ne_top probOutput_le_one⟩)
  rw [gap,original,independent] at he
  refine he.trans (add_le_add le_rfl
    (CleanTrials.uniform _ hv t (fun x ↦ ((B x).card:ℝ) ≤ p*N) hd' ?_))
  exact fun x hx ↦ ht.trans (mul_le_mul_of_nonneg_left (rate_bound k hn' B x hq hh hx)
    (by positivity))

end

end FormalProof4FHE.LWE.GSWOneCircular.PhaseTrials
