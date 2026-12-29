import FormalProof4FHE.LWE.GSWOneCircularExtraCircuitSecurity

/-! # Negligible overhead for a single exact additional sample -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ExtraPrivacy
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FreeSet (aux)

open Tangent.Clique.Direct.Reorder.Block.Fixed (total)

open FixedBlock (allowance)

open Tangent.Clique.Direct.Flip.Original (size size_eq)

open SampleHash (Room loss)

open ExtraCircuit (joint)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

/-! ## Room for full-width extraction with one bit per column -/

section
local notation "J" i:arg => FreeSet.index i
local notation "w" i:arg => width (FreeSet.index i)
local notation "d" i:arg => aux i
local notation "n" i:arg => Nat.choose (aux i) 2
local notation "E" i:arg => narrowPrecision (FreeSet.index i)
local notation "B" i:arg => Nat.choose (aux i) 2 * (narrowPrecision (FreeSet.index i) * 2^1)

def bits (i : ℕ) := Nat.log 2 (2 * B i + 1) + 1

noncomputable def magnitude : Polynomial ℕ := 16 * (Polynomial.X+1)^14 + 1

noncomputable def gates (P : Polynomial ℕ) :=
  FirstMask.budget ((size^2+1)*FirstMask.budget P)

theorem count (i : ℕ) : n i ≤ (dimension i)^2 :=
  (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (IntervalTriangle.room i) _)

theorem cost_bound (P : Polynomial ℕ) (i : ℕ) :
    ExtraCircuit.cost (d i) (n i) (w i) (P.eval i) ≤ (gates P).eval i := by
  refine le_trans ?_ (FirstMask.bound i _)
  unfold ExtraCircuit.cost FirstMask.gates
  have ht := CleanSample.budget_bound i P
  rw [Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_one,Polynomial.eval_pow,size_eq]
  have he := Nat.mul_le_mul (Nat.add_le_add_right (count i) 1) ht
  rw [Nat.mul_add (n i+1),Nat.add_mul (n i) 1 (P.eval i),one_mul] at he
  omega

theorem room : ∀ᶠ i in atTop, Room (J i) (d i) (n i) 1 (w i) := by
  filter_upwards [FreeSet.growing.eventually (eventually_ge_atTop 4)] with i hi
  have hw : 1 ≤ w i := by
    change 0 < w i
    unfold width scale
    positivity
  have hd : 8 * w i ≤ d i := by
    unfold aux
    exact Nat.mul_le_mul_right _ (by omega)
  have hn : w i * (d i + 1) + w i ≤ n i := by
    rw [Nat.choose_two_right,Nat.le_div_iff_mul_le (by decide)]
    have ht := Nat.mul_le_mul_left (d i) (show 4 * w i ≤ d i - 1 by omega)
    nlinarith
  have h := Nat.mul_le_mul_right (d i + 1) hw
  rw [one_mul] at h
  exact ⟨hw,by omega,by rw [one_mul]; exact hn⟩

theorem magnitude_bound (i : ℕ) : 2 * B i + 1 ≤ magnitude.eval i := by
  simp only [magnitude,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_X,Polynomial.eval_one,Polynomial.eval_ofNat]
  have hd : dimension i = 2 * (i+1)^5 := by
    simp [dimension,RecursiveFeatureBootstrapParameters.dimension,
      RecursiveFeaturePublicKeyParameters.dimension,binaryDimension,scale]
  have hb : E i ≤ (i+1)^4 :=
    Nat.pow_le_pow_left (Nat.succ_le_succ (FreeSet.below_outer i)) 4
  apply Nat.succ_le_succ
  refine (Nat.mul_le_mul_left 2 (Nat.mul_le_mul (count i)
    (Nat.mul_le_mul_right (2^1) hb))).trans ?_
  rw [hd]
  exact le_of_eq (by ring)

theorem covers (i : ℕ) : 2 * B i ≤ 2^(bits i) :=
  (Nat.le_succ _).trans (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le

theorem small (i : ℕ) : 2^(bits i + 1) ≤ 4 * magnitude.eval i := by
  have h := Nat.pow_log_le_self 2 (show 2 * B i + 1 ≠ 0 by omega)
  have hg := magnitude_bound i
  rw [bits,pow_succ,pow_succ]
  omega

theorem enough : ∀ᶠ i in atTop, bits i < w i := by
  filter_upwards [FreeSet.growing.eventually (eventually_ge_atTop (6*16)),eventually_ge_atTop 8]
    with i hr hi
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  refine (small i).trans (le_trans ?_ ((IntervalTriangle.power i 16 (by omega) hr).trans
    (Nat.pow_le_pow_right (by decide) (Nat.div_le_self _ 3))))
  simp only [magnitude,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_X,Polynomial.eval_one,Polynomial.eval_ofNat]
  rw [show 16 = 14+2 by rfl,pow_add]
  have hg : 81 ≤ (i+1)^2 := Nat.pow_le_pow_left (by omega : 9 ≤ i+1) 2
  have hp : 1 ≤ (i+1)^14 := Nat.one_le_pow _ _ (by omega)
  nlinarith [Nat.mul_le_mul_left ((i+1)^14) hg]

end

/-! ## Negligibility of the joint extraction losses -/

section
local notation "w" i:arg => width (FreeSet.index i)
local notation "B" i:arg => Nat.choose (aux i) 2 * (narrowPrecision (FreeSet.index i) * 2^1)
local notation "eta" i:arg => loss 1 (width (FreeSet.index i))
  (Nat.choose (aux i) 2 * (narrowPrecision (FreeSet.index i) * 2^1))
local notation "num" i:arg => Nat.choose (aux i) 2 + 1
local notation "allowance" i:arg ε:arg => ExtraCircuit.error (width (FreeSet.index i)) 1
  (width (FreeSet.index i)) (Nat.choose (aux i) 2 * (narrowPrecision (FreeSet.index i) * 2^1))
  (bits i) (Nat.choose (aux i) 2 + 1) ε

theorem extraction : negligible (fun i ↦ ENNReal.ofReal (eta i)) := by
  refine TableMoment.root (fun i ↦ Real.sqrt_nonneg _) ?_
    (scaled (2*magnitude) FreeSet.decay)
  refine Eventually.of_forall fun i ↦ ?_
  unfold loss
  rw [Real.sq_sqrt (by positivity), Polynomial.eval_mul,Polynomial.eval_ofNat,div_pow,one_pow,
    Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]
  have ht : ((2*B i+1:ℕ):ℝ) ≤ (↑(magnitude.eval i:ℕ):ℝ) := by exact_mod_cast magnitude_bound i
  rw [show (1:ℝ)+(1:ℝ) = (2:ℝ) by norm_num,← mul_div_assoc,← mul_div_assoc,mul_one,mul_comm _ 2]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht (by norm_num)) (by positivity)

noncomputable def total (i : ℕ) (ε : ℝ) :=
  allowance i ε + 2 * (w i:ℝ) * Real.sqrt ε

theorem positive (i : ℕ) (ε : ℝ) : 0 ≤ total i ε := by
  unfold total ExtraCircuit.error loss
  positivity

theorem small_total {ε : ℕ → ℝ} (he : negligible (fun i ↦ ENNReal.ofReal (ε i)))
    (hn : ∀ i, 0 ≤ ε i) : negligible (fun i ↦ ENNReal.ofReal (total i (ε i))) := by
  have hs : negligible (fun i ↦ ENNReal.ofReal (Real.sqrt (ε i))) :=
    TableMoment.root (fun _ ↦ Real.sqrt_nonneg _)
      (Eventually.of_forall fun i ↦ (Real.sq_sqrt (hn i)).le) he
  have hw : negligible (fun i ↦ ENNReal.ofReal (2 * (w i:ℝ) * Real.sqrt (ε i))) := by
    refine negligible_of_le ?_ (scaled (2 * (Polynomial.X+1)^2) hs)
    intro i
    apply ENNReal.ofReal_le_ofReal
    refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    simp only [Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_pow,
      Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one]
    exact_mod_cast Nat.mul_le_mul_left 2 (IntervalTriangle.widths i).2.2
  refine negligible_of_le ?_ (negligible_ofReal_add (negligible_ofReal_add
    (scaled magnitude (negligible_ofReal_add (scaled (2*(size^2+1)) hw) (scaled 4 extraction)))
    (scaled (3*(4*magnitude)) hs)) hw)
  intro i
  apply ENNReal.ofReal_le_ofReal
  unfold total ExtraCircuit.error
  simp only [Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_pow,Polynomial.eval_add,
    size_eq,Polynomial.eval_one,Nat.cast_ofNat,Nat.cast_mul]
  have hb : ((2*B i+1:ℕ):ℝ) ≤ (↑(magnitude.eval i:ℕ):ℝ) := by exact_mod_cast magnitude_bound i
  have hc : (↑(num i : ℕ):ℝ) ≤ (↑(dimension i^2+1:ℕ):ℝ) := by
    exact_mod_cast Nat.add_le_add_right (count i) 1
  have ht : (2:ℝ)^(bits i+1) ≤ 4 * (↑(magnitude.eval i:ℕ):ℝ) := by exact_mod_cast small i
  have hg : 0 ≤ eta i := Real.sqrt_nonneg _
  gcongr

end

end FormalProof4FHE.LWE.GSWOneCircular.ExtraPrivacy
