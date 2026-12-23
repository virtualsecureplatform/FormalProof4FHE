import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutRolledFit

/-! # A single test for every binary labelling of every edge -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate
open Tangent.Clique.Direct.Flip.Original (size size_eq)

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "W" => width k
local notation "S" => StoredParity.Circuit.wires k
local notation "V" => View k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "raw" => batch (modulus k) N M W

open Filter
variable (f : Guess k)

local notation "Y" => Body k
local notation "signal" => StoredParity.signal (native k) (publicSamples k)

local notation "r₀" => publicSamples k
local notation "vec" => Recycle.Vec (modulus k) N
local notation "src" => Recycle.Table vec r₀
variable {m : ℕ}

open Disclosure.Selective.Counts (radixSize upWord up_product upMask reducedSignal up_norm
  radix_factor downWord down_up_low digitWeight digit_small up_gates)
open TFHE.NoiseBounds
local notation "D" => radixSize k
local notation "Z" => ZMod (radixSize k)
local notation "B" => GSWOneCircular.weight k
local notation "w" => (width k - cutoff k)
local notation "lo" => Fin (GSWOneCircular.weight k)
local notation "low" => Fin (publicSamples k) → Fin (dimension k) → Fin (GSWOneCircular.weight k)
local notation "hi" => Recycle.Table (Recycle.Vec (radixSize k) (dimension k)) (publicSamples k)
local notation "pub" => BatchTranscript Z N r₀
local notation "auxB" => BatchTranscript Z N M


local notation "T" => ZMod (radixSize k * radixSize k)
local notation "mag" => LatticeCrypto.centeredRepr
local notation "coef" => digitWeight k ∘ GSWMixedStoredView.weight (native k) N r₀
local notation "kind" => shape (native k) N r₀

local notation "Square" => Matrix (Fin N) (Fin N) T
local notation "VectorT" => Fin N → T
local notation "NoiseT" => Edge k → T

local notation "MatE" => Matrix (Edge k) (Edge k) T
local notation "MatA" => Matrix (Edge k) (Fin N) T
local notation "E₀" => Fintype.card (Edge k)

def readsCut (F : System k → Bool) (b : ℕ) (C : Coefficients k) :=
  ∀ (s : Secret k) (e : NoiseT), (∀ j, (mag (e j)).natAbs ≤ b) →
    ∀ v : Edge k → Bool, F (cutSystem k C s e v) = true ↔ v = cutBits k s

noncomputable def cutRisk (F : System k → Bool) (b : ℕ) :=
  𝔼 C, if readsCut k F b C then (0:ℝ) else 1

theorem cut_unrestricted (hk : 1 ≤ k) (g : System k → Secret k) (p : Picks k)
    (b : ℕ) (hb : 4*b < D) (C : Coefficients k)
    (hg : universalAt k g p (2*b+N) (restrictMasks k p (C - incident k)))
    (hu : universalAt k g p (2*b+N) (restrictMasks k p (rolledMasks k hk (C - incident k)))) :
    readsCut k (accepts k g b) b C := by
  intro s e he v
  have h : universalAt k g p b (restrictMasks k p (C - incident k)) := by
    intro X hx t ht
    exact hg X hx t (fun j ↦ (ht j).trans (by omega))
  let X := cutSystem k C s e v
  constructor
  · intro ha
    have hc : consistent k (g X) X b := of_decide_eq_true ha
    have hi' := low_unique k g p (2*b+N) (rolled k hk X) hu _ _
      (roll_consistent k hk _ X b hc) (roll_cut k hk C s e v b he)
    rw [hi'] at hc
    funext j
    have ht := centeredRepr_sub_natAbs_le
      (residual k s (productBit k s j) (X j)) (e j)
    have hm := ht.trans (Nat.add_le_add (hc j) (he j))
    rw [show X = cutSystem k C s e v from rfl,cut_phase k hk,add_sub_cancel_right] at hm
    have hn := half_separated k hk b hb
    cases h₁ : v j <;> cases h₂ : cutBits k s j <;> try rfl
    all_goals simp [h₁,h₂] at hm
    · omega
    have hv' := (centeredRepr_sub_natAbs_le (e j)
      (residual k s (productBit k s j) (X j))).trans (Nat.add_le_add (he j) (hc j))
    simp [X,cut_phase k hk,h₁,h₂] at hv'
    omega
  rintro rfl
  exact (cut_correct k hk g p b hb C h s e he _ (fun _ ↦ rfl)).mpr rfl

theorem cut_risk_bound (hk : 1 ≤ k) (g : System k → Secret k) (p : Picks k)
    (b : ℕ) (hb : 4*b < D) :
    cutRisk k (accepts k g b) b ≤ 2 * systemRisk k g p (2*b+N) := by
  let cost : Coefficients k → ℝ := fun C ↦
    if universalAt k g p (2*b+N) (restrictMasks k p C) then 0 else 1
  have hc (σ : Equiv.Perm (Coefficients k)) :
      systemRisk k g p (2*b+N) = 𝔼 C, cost (σ C) := by
    unfold systemRisk
    rw [← restrict_uniform k p]
    exact (Fintype.expect_equiv σ _ cost (fun _ ↦ rfl)).symm
  let τ := Equiv.subRight (incident k)
  rw [two_mul,hc τ]
  have ht := (hc τ).symm.trans (hc (τ.trans (rolledMasks k hk)))
  conv_rhs => rhs; rw [ht]
  rw [← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro C _
  change (if readsCut k (accepts k g b) b C then (0:ℝ) else 1) ≤
    cost (C - incident k) + cost (rolledMasks k hk (C - incident k))
  unfold cost
  split <;> split <;> split <;> norm_num
  rename_i hn h hu
  exact hn (cut_unrestricted k hk g p b hb C h hu)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
