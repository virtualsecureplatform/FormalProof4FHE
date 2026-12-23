import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftCycleBitCross
import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftCycleBitLocal

/-! # Counting the subset parities available for partial recovery -/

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


variable (d : ℕ)

theorem count_lower (hk : d ≤ k) (hs : 2*k ≤ S.card) :
    ((k:ℝ)+1)^d ≤ (d.factorial : ℝ) * Fintype.card (↥(S.powersetCard d)) := by
  have he : Fintype.card (↥(S.powersetCard d)) = S.card.choose d := by
    rw [Fintype.card_coe,Finset.card_powersetCard]
  rw [he]
  have hn := Nat.pow_sub_le_descFactorial S.card d
  rw [Nat.descFactorial_eq_factorial_mul_choose] at hn
  exact_mod_cast (Nat.pow_le_pow_left (by omega : k+1 ≤ S.card+1-d) d).trans hn

theorem count_bound (hk : d ≤ k) (hs : 2*k ≤ S.card) (ε : ℝ) (hp : 0 ≤ ε)
    (h : ∀ a : Finset I, a ⊆ S → a.Nonempty → a.card ≤ d+d →
      |expectation 𝒯 (errChar k f a)| ≤ ε) :
    partialWin k f S ≤ ε + (d.factorial : ℝ) / ((k:ℝ)+1)^d := by
  let n := (Fintype.card (↥(S.powersetCard d)) : ℝ)
  have hn : ((k:ℝ)+1)^d ≤ (d.factorial : ℝ) * n := count_lower k S d hk hs
  have hpos : 0 < n := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) hn)
    (by positivity)
  have hu : 1 ≤ (d.factorial / ((k:ℝ)+1)^d) * n := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),one_mul]
    exact hn
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hpos)
  refine (energy_upper k f S d ε hp h).trans ?_
  rw [mul_add]
  refine add_le_add le_rfl ?_
  convert mul_le_mul_of_nonneg_left hu hpos.le using 1 <;> ring

open Filter
open scoped Topology

variable (F : ∀ j, Guess j) (sets : ∀ j, Finset (Fin (dimension j)))

def Quiet : Prop :=
  ∀ d : ℕ, ∃ g : ℕ → ℝ, (∀ j, 0 ≤ g j) ∧ negligible (fun j ↦ ENNReal.ofReal (g j)) ∧
    ∀ j (a : Finset (Fin (dimension j))), a ⊆ sets j → a.Nonempty → a.card ≤ d →
      |expectation (target j) (errChar j (F j) a)| ≤ g j

theorem quiet_secure (hs : ∀ᶠ j in atTop, 2*j ≤ (sets j).card) (hq : Quiet F sets) :
    negligible (fun j ↦ ENNReal.ofReal (partialWin j (F j) (sets j))) := by
  have hn (j : ℕ) : 0 ≤ partialWin j (F j) (sets j) := by
    unfold partialWin expectation
    refine Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ?_
    dsimp only
    split <;> norm_num
  rw [negligible_ofReal_iff hn]
  intro b
  obtain ⟨g,hg,hu,h⟩ := hq (b+1+(b+1))
  have ht := (negligible_ofReal_iff hg).mp hu b
  have ht' : Tendsto (fun j : ℕ ↦ ((b+1).factorial:ℝ) / ((j:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono
      (fun j : ℕ ↦ show (j:ℝ) ≤ j + 1 by linarith) tendsto_natCast_atTop_atTop)
  have hj := ht.add ht'
  rw [zero_add] at hj
  refine squeeze_zero' (Eventually.of_forall fun j ↦ mul_nonneg (by positivity) (hn j)) ?_ hj
  filter_upwards [hs,eventually_ge_atTop (b+1)] with j ha hb
  have he := count_bound j (F j) (sets j) _ hb ha _ (hg j) (h j)
  refine (mul_le_mul_of_nonneg_left he (by positivity : (0:ℝ) ≤ (j:ℝ)^b)).trans ?_
  rw [mul_add]
  refine add_le_add le_rfl ?_
  rw [pow_succ,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  have hx := pow_le_pow_left₀ (by positivity) (show (j:ℝ) ≤ j+1 by linarith) b
  convert mul_le_mul_of_nonneg_right hx
    (by positivity : 0 ≤ ((b+1).factorial:ℝ) * (j+1)) using 1 <;> ring

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
