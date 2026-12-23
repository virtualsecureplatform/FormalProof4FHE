import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftCycleBitUniform

/-! # Necessary behavior on a common infinite set of parameters -/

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


open Filter
open scoped Topology

variable (d : ℕ)

noncomputable def tolerance (j l : ℕ) := (l.factorial : ℝ) / ((j:ℝ)+1)^l

def largeWin := 3 * tolerance k d < wins k f

theorem tol_pos : 0 < tolerance k d :=
  div_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (by positivity)

variable (F : ∀ j, Guess j)

theorem frequently_large (h : ¬negligible (fun j ↦ ENNReal.ofReal (wins j (F j)))) :
    ∃ d : ℕ, ∃ᶠ j in atTop, largeWin j (F j) d := by
  by_contra hn
  apply h
  have hp (j : ℕ) : 0 ≤ wins j (F j) := by
    rw [wins_target]
    unfold expectation
    refine Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ?_
    dsimp only
    split <;> norm_num
  rw [negligible_ofReal_iff hp]
  intro b
  have ht : Tendsto (fun j : ℕ ↦ 3*((b+1).factorial:ℝ) / ((j:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono
      (fun j : ℕ ↦ show (j:ℝ) ≤ j + 1 by linarith) tendsto_natCast_atTop_atTop)
  refine squeeze_zero' (Eventually.of_forall fun j ↦ mul_nonneg (by positivity) (hp j)) ?_ ht
  have he : ∀ᶠ j in atTop, ¬largeWin j (F j) (b+1) :=
    not_frequently.mp (fun hh ↦ hn ⟨b+1,hh⟩)
  filter_upwards [he] with j hj
  refine (mul_le_mul_of_nonneg_left (le_of_not_gt hj) (by positivity : (0:ℝ) ≤ (j:ℝ)^b)).trans ?_
  rw [tolerance,pow_succ,← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀
    (by positivity) (by positivity)]
  have hx := pow_le_pow_left₀ (by positivity) (show (j:ℝ) ≤ j+1 by linarith) b
  convert mul_le_mul_of_nonneg_right hx
    (by positivity : 0 ≤ 3*((b+1).factorial:ℝ) * (j+1)) using 1 <;> ring

def Rebuild (z : Arr) : Prop :=
  ∃ s : Finset I, 2*k ≤ s.card ∧
    ∀ a : Finset I, a ⊆ s → a.Nonempty → a.card ≤ d+d →
      Predictable k m f a (tolerance k d) z

theorem rebuild_bound (hk : d ≤ k) (z : Arr) (h : Rebuild k m f d z) :
    wins k f ≤ tolerance k d + allOff k m f (d+d) z + tolerance k d := by
  obtain ⟨s,hs,he⟩ := h
  apply (partial_ge k f s).trans
  refine count_bound k f s d hk hs _
    (add_nonneg (tol_pos _ _).le (all_pos _ _ _ _ _)) ?_
  intro a ha hn hd
  exact (predictable_bound _ _ _ _ _ _ (he a ha hn hd)).trans
    (add_le_add le_rfl (all_le k m f a _ z hn (hd.trans (Nat.le_succ _))))

noncomputable def rare :=
  expectation ν fun z ↦ if largeWin k f d ∧ Rebuild k m f d z then (1:ℝ) else 0

theorem rare_bound (hk : d ≤ k) :
    rare k m f d ≤ ((k:ℝ)+1)^d * bill k m f (d+d) := by
  rw [rare,bill,← expectation_const_mul]
  apply Span.mono_E
  intro z
  split
  next h =>
    have he := rebuild_bound k m f d hk z h.2
    have hu : tolerance k d ≤ allOff k m f (d+d) z := by
      have := h.1
      unfold largeWin at this
      linarith
    apply le_trans _ (mul_le_mul_of_nonneg_left hu (by positivity : (0:ℝ) ≤ ((k:ℝ)+1)^d))
    rw [tolerance,mul_div_cancel₀ _ (by positivity)]
    exact_mod_cast Nat.factorial_pos d
  exact mul_nonneg (by positivity) (all_pos _ _ _ _ _)

variable (hf : ∀ j i, Builds (wires j) {fun v ↦ F j v i} (B.eval j))

include hl hf in
theorem rare_secure (P : Polynomial ℕ) :
    negligible (fun j ↦ ENNReal.ofReal (rare j (P.eval j) (F j) d)) := by
  refine negligible_of_eventuallyLE ?_ (scaled ((Polynomial.X+1)^d)
    (bill_secure hl B (d+d) F hf P))
  filter_upwards [eventually_ge_atTop d] with j hj
  apply ENNReal.ofReal_le_ofReal
  simpa only [Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one,
    Nat.cast_pow,Nat.cast_add,Nat.cast_one] using rare_bound j (P.eval j) (F j) d hj

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
