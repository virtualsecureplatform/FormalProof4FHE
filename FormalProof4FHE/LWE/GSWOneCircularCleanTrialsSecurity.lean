import FormalProof4FHE.LWE.GSWOneCircularCleanTrialsSampling

/-! # A finite security bound from record sizes under uniform inputs -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.CleanTrials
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
open FreeSet (amount)
open UniformCharge (eval raw)
open UniformCharge (independent original)
open SparseClique (supports)
open ExposedGroups (StableAt Records loss)

section
variable (k : ℕ) {n : ℕ}
local notation "K" => (k+1)
local notation "N" => dimension k
local notation "m" => amount k
local notation "offer" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k
local notation "fair" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "realView" => GSWOneCircular.real (native k) (dimension k) (publicSamples k) (noise k)
local notation "Cover" => HelperEntropy.Observation k → Finset (Fin (dimension k))
local notation "Dets" => Fin (dimension k) → ViewObserver k
local notation "Blocks" => supports (dimension k) n

theorem first {B : Cover} {F : offer} {b : ℕ} (hf : Mixture wire F b)
    (hs : StableAt k n B F) : Tests k n b B 0 (eval k F) :=
  ⟨F,by simpa [depth] using hf,hs,rfl⟩

theorem always {B : Cover} {F : offer} (b : ℕ)
    (hs : StableAt k n B F) : Tests k n b B 0 (fun _ ↦ 1) := by
  refine ⟨_,ShiftBounds.constant k true _,?_,?_⟩
  · intro A ha y x he hu
    exact ⟨by simp [ShiftBounds.below,eval],(hs A ha y x he hu).2⟩
  funext x
  simp [ShiftBounds.below,eval]

theorem identity (B : Cover) (F : offer) :
    gap (raw k) (fun x ↦ eval k F x * rate (probe k (n := n) B) x) =
      𝔼 A ∈ Blocks, ExposedGroups.difference k B F A := by
  rw [ActiveSet.subtype_mean]
  simp only [rate,Finset.mul_expect]
  rw [mix]
  rfl

theorem compare {b c t : ℕ} {δ : ℝ} (hu : GroupOffsets.Bound k c δ)
    (hp : 0 ≤ δ) (hm : m ≤ n) (hn : n ≤ K)
    {B : Cover} {D : Dets} (hb : Records k D B)
    (hd : ∀ i, Mixture wire (D i) b)
    (hr : depth n b t ≤ c) :
    Comparison (raw k) (probe k (n := n) B) (Tests k n b B) t (loss k n δ / 2^n) := by
  rintro r h f ⟨F,hf,hs,rfl⟩
  have hj : depth n b (r+1) ≤ depth n b t := by
    unfold depth
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _
  have hj' : depth n b r + n*(b+2) ≤ c := by
    unfold depth at hj hr ⊢
    rw [Nat.succ_mul] at hj
    omega
  rw [identity,le_div_iff₀ (by positivity),mul_comm]
  refine le_trans (mul_le_mul_of_nonneg_left (Finset.abs_expect_le _ _) (by positivity)) ?_
  exact ExposedGroups.stable k hu hp hm hn hb hd hf hj' hs

noncomputable def failures (p : ℝ) (B : Cover) :=
  𝔼 x, if ((B x).card:ℝ) ≤ p*N then (0:ℝ) else 1

/-- Each trial samples n distinct positions. The record may be large on real
inputs. It is enough to bound its size on most independent uniform views. -/
theorem finite {b c t : ℕ} {δ : ℝ} (hu : GroupOffsets.Bound k c δ)
    (hp : 0 ≤ δ) (hm : m ≤ n) (hn : n ≤ K)
    {B : Cover} {D : Dets} {F : offer} (hb : Records k D B)
    (hd : ∀ i, Mixture wire (D i) b) (hf : Mixture wire F b)
    (hs : StableAt k n B F) (hr : depth n b t ≤ c)
    {p q d : ℝ} (hq : 0 ≤ q) (hd' : 0 < d)
    (hh : (n:ℝ) ≤ (1 - q - p)*N) (ht : d ≤ t * q^n) :
    |score realView F - score fair F| ≤
      2 * (t * (loss k n δ / 2^n)) + (1/d + failures k p B) := by
  have hn' : n ≤ N := by
    rw [Switch.Slice.Partial.Graph.Owners.Combined.Active.size_eq]
    have : K ≤ K^5 := Nat.le_self_pow (by decide) _
    omega
  have : Nonempty Blocks := by
    rw [Finset.nonempty_coe_sort,← Finset.card_pos,SparseClique.size]
    exact Nat.choose_pos hn'
  have hl := compare k hu hp hm hn hb hd hr
  have hv := valid k (n := n) B
  have he := restore (raw k) _ (extend k hb hd) hl hv (always k b hs) (first k hf hs)
    (fun _ ↦ ⟨ENNReal.toReal_nonneg,ENNReal.toReal_mono ENNReal.one_ne_top probOutput_le_one⟩)
  rw [gap,original,independent] at he
  refine he.trans (add_le_add le_rfl (uniform _ hv t (fun x ↦ ((B x).card:ℝ) ≤ p*N) hd' ?_))
  exact fun x hx ↦ ht.trans (mul_le_mul_of_nonneg_left (rate_bound k hn' B x hq hh hx)
    (by positivity))

end

end FormalProof4FHE.LWE.GSWOneCircular.CleanTrials
