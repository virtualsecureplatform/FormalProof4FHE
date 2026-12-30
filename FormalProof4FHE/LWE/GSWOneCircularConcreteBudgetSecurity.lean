import FormalProof4FHE.LWE.GSWOneCircularTwoStageSecurity

/-! # Explicit budgets for the original fresh GSW key and operational IND-CPA -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ConcreteBudget
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWAccumulator GSWMasking GSWPublicKey
open GSWQuadraticPreimageGSW (StoredAdversary)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open Switch.Slice.Partial.Graph.Gates.Unread (loss)
open FiniteBlock (Ordinary work masking bias)
open Finset
open PublicChallenge (extra)

/-! ## Checking the original reusable noise budget with natural numbers -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "W" => width k
local notation "view" => StoredParity.Circuit.View k
variable (χ : ProbComp (ZMod (modulus k)))

def required :=
  let r := RecursiveFeatureBootstrapParameters.featureRows k
  let u := RecursiveFeatureBootstrapParameters.growth k
  (16*r)^2 * r * u * (u+1)

def charge (b : ℕ) :=
  extra k + (2*b+3) + 2*((N+1) * count k * W * adder W + 1)

/-- Number of bits in the rectangular stored view using the native
fixed-width encoding, including all public and control entries. -/
def keyBits := (N+1) * count k * W

theorem work_eq (b : ℕ) : work k (extra k+(2*b+3)) = charge k b :=
  FiniteBlock.work_eq _ _

theorem correct (hk : 1 ≤ k) (hr : required k < 2^scale k) :
    Operational.Correct k (fresh k) := by
  refine Operational.correct k (multiplier k) ?_ _ ?_
  · calc
      _ ≤ (budgetPolynomial (multiplier k)).eval k * radius k := budget_le_polynomial _ _
      _ = required k * wideRadius k := by
        rw [budgetPolynomial_eval,multiplier_eval,Nat.mul_assoc _ (weight k)]
        rfl
      _ < 2^scale k * wideRadius k := Nat.mul_lt_mul_of_pos_right hr (by
        unfold wideRadius weight radius
        positivity)
      _ = modulus k := radius_eq k hk
  · rw [keyBound_eq]
    exact fresh_bound k

end

/-! ## The finite masking and unread-coordinate losses -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "W" => width k
local notation "q" => modulus k
local notation "pub" => publicSamples k
variable (χ : ProbComp (ZMod (modulus k)))

theorem root :
    Real.sqrt ((q:ℝ)^(N+1) / 2^pub) ≤ 1 / 2^k := by
  have he : (q:ℝ) ^ (N+1) =
      (2:ℝ) ^ GSWQuadraticPreimageParameters.growth k := by
    unfold modulus GSWQuadraticPreimageParameters.growth
    push_cast
    rw [← pow_mul,Nat.mul_comm]
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  rw [he,publicSamples,div_pow,one_pow,← pow_mul,Nat.mul_comm k 2]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [one_mul,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (Nat.le_succ _)

def coefficient := N^2 + (N+1)*W

theorem losses :
    loss k + masking k ≤ (coefficient k:ℝ) / 2^k := by
  have hr := root k
  have hs : Real.sqrt ((q:ℝ)^(N+1) / 2^pub) / 2 ≤ 1 / 2^k := by
    linarith only [hr,show 0 ≤ (1:ℝ)/2^k by positivity]
  unfold loss masking coefficient
  rw [show (native k).levels = W by rfl,div_pow,one_pow]
  rw [Nat.cast_add (N^2),Nat.cast_pow,Nat.cast_mul (N+1),Nat.cast_add N,Nat.cast_one]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left hs (show 0 ≤
    ((N:ℝ)+1)*W by positivity))).trans ?_
  exact le_of_eq (by ring)

theorem small {z : ℕ} (h : coefficient k * 2^z ≤ 2^k) :
    loss k + masking k ≤ 1 / 2^z := by
  refine (losses k).trans ?_
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [one_mul]
  exact_mod_cast h

end

/-! ## Finite integer checks for correctness and the two security games -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "g" => native k
local notation "pub" => publicSamples k
local notation "S" => StoredParity.Circuit.wires k
local notation "offer" => ViewObserver k
local notation "Attack" => StoredAdversary (native k) (dimension k) (publicSamples k)
variable (χ : ProbComp (ZMod (modulus k)))

/-- The first budget b is for a GSW adversary. The larger budget t is
for ordinary LWE. The exponent z applies to the additive statistical loss. -/
structure Check (d b t z : ℕ) : Prop where
  positive : 1 ≤ k
  budget : required k < 2^scale k
  inner : 0 < d
  fits : d ≤ (k+1)^5
  gates : (2*b+3) * (2*d) < (k+1)^15
  cost : charge k b ≤ t
  statistics : coefficient k * 2^z ≤ 2^k

variable {d b t z : ℕ} {ε : ℝ}

theorem ordinary (hc : Check k d b t z) (hl : Ordinary k (fresh k) d t ε) :
    Ordinary k (fresh k) d (work k (extra k+(2*b+3))) ε := by
  rw [work_eq]
  exact fun f hf ↦ hl f (hf.budget hc.cost)

theorem indCPA (hc : Check k d b t z) (hl : Ordinary k (fresh k) d t ε)
    (A : Attack) (ha : TwoStage.Bounded k A b) :
    bias k (fresh k) A ≤ ε + 1 / 2^z := by
  have h := TwoStage.indCPA k (fresh k) (ordinary k hc hl)
    hc.inner hc.fits hc.gates A ha
  exact h.trans (by linarith only [small k hc.statistics])

theorem stored (hc : Check k d b t z) (hl : Ordinary k (fresh k) d t ε)
    (F : offer) (hf : Mixture S F b) :
    advantage g N pub (fresh k) F ≤ 2*ε + 1 / 2^z := by
  have hb : b * (2*d) < (k+1)^15 :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (show b ≤ 2*b+3 by omega)) hc.gates
  have hw : work k b ≤ t := by
    refine le_trans ?_ hc.cost
    rw [FiniteBlock.work_eq]
    unfold charge
    omega
  have hm : 0 ≤ masking k := by unfold masking; positivity
  have h := FiniteBlock.stored k (fresh k) (ε := ε)
    (fun f h ↦ hl f (h.budget hw)) hc.inner hc.fits hb F hf
  exact h.trans (by linarith only [small k hc.statistics,hm])

theorem family (hc : Check k d b t z) (hl : Ordinary k (fresh k) d t ε) :
    Operational.Correct k (fresh k) ∧
    (∀ A : Attack, TwoStage.Bounded k A b → bias k (fresh k) A ≤ ε + 1 / 2^z) ∧
    (∀ F : offer, Mixture S F b → advantage g N pub (fresh k) F ≤ 2*ε + 1 / 2^z) :=
  ⟨correct k hc.positive hc.budget,indCPA k hc hl,stored k hc hl⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.ConcreteBudget
