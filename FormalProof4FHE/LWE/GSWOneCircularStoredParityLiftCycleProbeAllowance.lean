import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftCycleProbeAdaptive

/-! # Paying for adaptive frequencies with the full dimension -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open scoped Classical

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "K" => real (native k) N (publicSamples k) (fresh k)
local notation "U" => ideal (native k) N (publicSamples k)
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)

open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
local notation "AType" => Mask k
local notation "Z" => zero (native k) N (publicSamples k) (fresh k)
local notation "noise" => ProbComp.sampleIID M (fresh k)

open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval)
local notation "Q" => StoredParity.signal (native k) (publicSamples k)
local notation "R" => ZMod (modulus k)
local notation "W" => (2 : ZMod (modulus k)) ^ cutoff k


local notation "E" => allBits k
local notation "sig" => Triangle.signal (q := modulus k) 0
local notation "V" => Vertices k
local notation "Piv" => Edges k

local notation "I" => Fin (dimension k)
local notation "entry" => Orbit.scalar (allBits k)

local notation "J" => Triangle.Index (dimension k)


attribute [local instance] dim_ne
local notation "T" => direction k
local notation "nSq" => (dimension k * dimension k : ℕ)

open IntervalCover.Circuit IntervalCover.Circuit.Gates.Validation
open IntervalCover.Circuit.Gates.Decode
variable (D : ViewObserver k)

local notation "μ" => path (direction k) (duration.eval k)
variable (i : Fin (dimension k)) (idx : ∀ j, Fin (dimension j)) (O : ∀ j, ViewObserver j)
    (hl : Hard dimension) (B : Polynomial ℕ) (ho : Small O B)

variable (m : ℕ)
local notation "Arr" => Fin m → Edges k
local notation "ν" => ProbComp.sampleIID m μ

variable (r : ℕ)
local notation "X" => Sample k
local notation "Y" => Edges k
local notation "𝒯" => target k
local notation "LeftFn" => Sample k → Edges k → Fin r → ℝ
local notation "RightFn" => Edges k → Fin r → ℝ

open Tangent.Clique.Direct.Flip.Original (size size_eq)

variable (f : Guess k) (S : Finset (Fin (dimension k)))


open Affine.Digits
local notation "src" => Correction.source k
local notation "blind" => ($ᵗ Secret k)
variable (plan : Feedback.Plan k)

variable (d : ℕ) (A : Menu k)

theorem allowance_growth :
    (roomModes k d : ℝ) * ((k:ℝ)+1)^d ≤ (N:ℝ)^d := by
  unfold roomModes
  push_cast
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  exact_mod_cast (show (k+1)^4 * (k+1) ≤ N by
    change _ ≤ 2*(k+1)^5 * 1
    norm_num [← pow_succ])

theorem adaptive_cost (ε : ℝ) (hp : 0 ≤ ε)
    (h : ((N:ℝ)^d)^2 * portion k (adaptiveEvent k f plan d A) ≤
      8 * ((((2*(d:ℝ)+1)^2 * N)^d + ε) +
        roomModes k d * (((2*(d:ℝ)+1)^2 * N)^d + ε))) :
    portion k (adaptiveEvent k f plan d A) ≤
      16 * roomModes k d * ε + 16 * ((2*(d:ℝ)+1)^2)^d / ((k:ℝ)+1)^d := by
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast NeZero.pos N
  have ht := one_le_pow₀ hn (n := d)
  have hr : 1 ≤ (roomModes k d : ℝ) := by
    unfold roomModes
    push_cast
    exact one_le_pow₀ (one_le_pow₀ (by linarith))
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (zero_lt_one.trans_le ht))
  refine h.trans ?_
  have hh := le_mul_of_one_le_left (by positivity :
    0 ≤ ((2*(d:ℝ)+1)^2 * N)^d + ε) hr
  refine le_trans (b := 16 * roomModes k d * (((2*(d:ℝ)+1)^2 * N)^d + ε))
    (by linarith) ?_
  rw [mul_add,mul_add (((N:ℝ)^d)^2),add_comm]
  refine add_le_add (le_mul_of_one_le_left (by positivity) (one_le_pow₀ ht)) ?_
  rw [mul_pow _ (N:ℝ),← mul_div_assoc,le_div_iff₀ (by positivity)]
  convert mul_le_mul_of_nonneg_left (allowance_growth k d)
    (by positivity : 0 ≤ 16 * (((2*(d:ℝ)+1)^2)^d * (N:ℝ)^d)) using 1 <;> ring

theorem adaptive_portion (p : Fin A.card → Finset (Fin (dimension k)))
    (hi : Function.Injective p)
    (he : ∀ g, projectList k g A = applyProbe k A.card (kernelTerm k A.card p) g)
    (ε : ℝ) (hp : 0 ≤ ε)
    (hg : |probeGap k (fun s a ↦ (probeValue k _ f plan (kernelTerm k _ p) d s a)^2)| ≤ ε)
    (hr : |probeGap k (fun _ a ↦ rawMoment k f plan d a)| ≤ ε) :
    portion k (adaptiveEvent k f plan d A) ≤
      16 * roomModes k d * ε + 16 * ((2*(d:ℝ)+1)^2)^d / ((k:ℝ)+1)^d := by
  apply adaptive_cost k f plan d A ε hp
  rw [probe_gap_law] at hg hr
  apply adaptive_energy
  · simp_rw [he]
    exact (sub_le_iff_le_add'.mp ((le_abs_self _).trans hg)).trans
      (add_le_add (uniform_square k _ f plan _ d (wave_contractive k _ p hi)) le_rfl)
  exact (sub_le_iff_le_add'.mp ((le_abs_self _).trans hr)).trans
    (add_le_add (raw_uniform k f plan d) le_rfl)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
