import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftCycleProbeBlind

/-! # Second moment bound on draws where the filtered response is large -/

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

variable (w : Fin m → Secret k → Secret k → ℝ) (d l : ℕ)
    (e : Sample k → Prop)

def Captures : Prop :=
  ∀ x, e x → ((N:ℝ)^d)^2 ≤ 4 * (probeValue k m f plan w d x.1 x.2)^2

noncomputable def portion :=
  expectation src fun x ↦ if e x then (1:ℝ) else 0

theorem portion_pos : 0 ≤ portion k e := by
  unfold portion expectation
  refine Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ?_
  dsimp only
  split <;> norm_num

theorem native_growth : (k:ℝ)+1 ≤ (N:ℝ) := by
  have ht : k+1 ≤ N := by
    change k+1 ≤ 2*(k+1)^5 * 1
    have := Nat.le_self_pow (by decide : 5 ≠ 0) (k+1)
    omega
  exact_mod_cast ht

theorem amortize (ε : ℝ) (hp : 0 ≤ ε)
    (h : ((N:ℝ)^d)^2 * portion k e ≤ 4 * (((2*(d:ℝ)+1)^2 * N)^d + ε)) :
    portion k e ≤ 4*ε + 4 * ((2*(d:ℝ)+1)^2)^d / ((k:ℝ)+1)^d := by
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast NeZero.pos N
  have ht := one_le_pow₀ hn (n := d)
  have hv := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ (k:ℝ)+1) (native_growth k) d
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (zero_lt_one.trans_le ht))
  refine h.trans ?_
  rw [mul_add,mul_add (((N:ℝ)^d)^2),add_comm]
  refine add_le_add (le_mul_of_one_le_left (by positivity) (one_le_pow₀ ht)) ?_
  rw [mul_pow _ (N:ℝ),← mul_div_assoc,le_div_iff₀ (by positivity)]
  convert mul_le_mul_of_nonneg_left hv
    (by positivity : 0 ≤ 4 * (((2*(d:ℝ)+1)^2)^d * (N:ℝ)^d)) using 1
  ring

theorem energy_portion (hc : Contractive k m w) (ht : Captures k m f plan w d e)
    (ε : ℝ) (hp : 0 ≤ ε)
    (hg : |probeGap k (fun s a ↦ (probeValue k m f plan w d s a)^2)| ≤ ε) :
    portion k e ≤ 4*ε + 4 * ((2*(d:ℝ)+1)^2)^d / ((k:ℝ)+1)^d := by
  apply amortize k d e ε hp
  rw [probe_gap_law] at hg
  have hu := uniform_square k m f plan w d hc
  have hb := (sub_le_iff_le_add'.mp ((le_abs_self _).trans hg)).trans (add_le_add hu le_rfl)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 4))
  rw [portion,← expectation_const_mul,← expectation_const_mul]
  apply Span.mono_E
  intro x
  split
  next h => rw [mul_one]; exact ht x h
  rw [mul_zero]
  positivity

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
