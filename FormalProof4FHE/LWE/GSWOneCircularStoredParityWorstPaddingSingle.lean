import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingMargin

/-! # A single public batch supplies all masks and the verification sample -/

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

abbrev Public := BatchTranscript R N r₀
abbrev PublicSolver := Public k → Batch k → Secret k

variable {l : ℕ} (c : Taps k m) (v : Fin l → Body k)

noncomputable def single : PublicSolver k := fun X H ↦
  compiled k f v ((fun i ↦ Recycle.recycle X (poolTap k c i)),
    Recycle.recycle X (checkTap k c), H)

def handles (g : PublicSolver k) (B : ℕ) (A : src) :=
  ∀ (s : Secret k) (e : Fin r₀ → R) (H : Batch k),
    (∀ j, (LatticeCrypto.centeredRepr (e j)).natAbs ≤ B) →
    Small k B (H.2 - (binaryEmbed s ᵥ* H.1 + signal s)) →
    g (Recycle.encode (binaryEmbed s) A e) H = s

noncomputable def publicRisk (g : PublicSolver k) (B : ℕ) :=
  𝔼 A : src, if handles k g B A then (0:ℝ) else 1

def passesAll (Q : Polynomial ℕ) (z : (Fin m → Pad k) × Pad k) :=
  solves k f z.1 v (tolerance (slack Q) k) z.2

theorem handles_of_passes (Q : Polynomial ℕ) (hw : r₀ * allowance Q k ≤ wideRadius k)
    (A : src) (hp : passesAll k f v Q (splitMasks k m (Recycle.mix A c))) :
    handles k (single k f c v) (allowance Q k) A := by
  intro s e H he hh
  rw [split_mix] at hp
  unfold single compiled
  simp only [Recycle.encode_mix]
  apply hp s (binaryEmbed s ᵥ* Recycle.rows (Recycle.mix A (checkTap k c)) +
    Recycle.mix e (checkTap k c)) (fun i ↦ binaryEmbed s ᵥ*
      Recycle.rows (Recycle.mix A (poolTap k c i)) + Recycle.mix e (poolTap k c i)) H
  · intro j
    simp only [Function.comp_apply,add_sub_cancel_left]
    exact (Recycle.mix_bound e _ he (checkTap k c) _).trans hw
  intro i j
  simp only [add_sub_cancel_left]
  exact (TFHE.NoiseBounds.centeredRepr_add_natAbs_le _ _).trans
    ((Nat.add_le_add (Recycle.mix_bound e _ he (poolTap k c i) j) (hh j)).trans (room k Q))

theorem reduce_pool (Q : Polynomial ℕ) (hw : r₀ * allowance Q k ≤ wideRadius k) (n : ℕ) :
    ∃ a : Taps k n, publicRisk k (single k f a v) (allowance Q k) ≤
      risk k f (tolerance (slack Q) k) n v + price k n := by
  obtain ⟨a,ha⟩ := choose_taps k (m := n) (passesAll k f v Q)
  refine ⟨a,le_trans ?_ ha⟩
  apply Finset.expect_le_expect
  intro A _
  unfold charge
  by_cases h : passesAll k f v Q (splitMasks k n (Recycle.mix A a))
  · rw [ite_eq_left h,ite_eq_left (handles_of_passes k f a v Q hw A h)]
  rw [ite_eq_right h]
  split <;> norm_num

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
