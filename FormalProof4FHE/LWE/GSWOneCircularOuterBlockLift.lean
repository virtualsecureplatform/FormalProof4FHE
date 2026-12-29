import FormalProof4FHE.LWE.GSWOneCircularResponseCoversSecurity

/-! # Lifting ordinary binary samples at the outer index -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.OuterBlock
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open IntervalCover (noise radiusAt)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open FormalProof4FHE.BlockBinary
open Tangent.Clique.Direct.Reorder.Block.Fixed Extrapolate GSWQuadraticPreimage
open NativeResize (gates movement)
open Tangent.Clique.Direct.Flip.Original (size_eq)
open StoredParity.Circuit.Correction.Worst.Padding
open OuterLWE (padding)

/-! ## Lifting ordinary binary LWE to the block modulus -/

section
variable (k : ℕ)
local notation "K" => (k+1)
local notation "N" => dimension k
local notation "M" => count k
local notation "q" => modulus k
local notation "B" => narrowPrecision (FreeSet.index k)
local notation "V" => modulus (FreeSet.index k)
local notation "U" => padding k (FreeSet.index k)
local notation "charge" x:arg => Reduction.loss (count k) (radiusAt k) (retries k) x
local notation "rate" => ((count k:ℝ) * (1/2:ℝ)^k)

theorem hash {d x : ℕ} (hd : d ≤ N) (hx : x ≤ V^(d+1)) :
    Recycle.cost M M x ≤ rate := by
  refine IntervalTriangle.cost_bound k M M x ?_
  have hv : V ≤ q := by
    unfold modulus
    exact Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_left (Nat.succ_le_succ (FreeSet.below_outer k)) 2)
  have hc : publicSamples k ≤ M := by unfold count errorCount; omega
  have hb : x ≤ q^(N+1) := hx.trans ((Nat.pow_le_pow_left hv _).trans
    (Nat.pow_le_pow_right (NeZero.pos _) (Nat.succ_le_succ hd)))
  exact (Nat.mul_le_mul_right _ hb).trans ((masking_cardinality_margin k).trans
    (Nat.pow_le_pow_right (by decide) hc))

def volume := U * ((N+1)*K^4)

theorem distance {d : ℕ} (hd : d ≤ N) :
    movement d M U B ≤ (M+2) * volume k := by
  have ha : B ≤ K^4 := Nat.pow_le_pow_left (Nat.succ_le_succ (FreeSet.below_outer k)) _
  have hu : U + d*U ≤ volume k := by
    have he := Nat.mul_le_mul_left U (Nat.le_mul_of_pos_right (N+1)
      (show 0 < K^4 by positivity))
    unfold volume
    rw [mul_add,mul_one,mul_comm U N,add_comm _ U] at he
    exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ hd) U).trans he
  have hh : U*B ≤ volume k := Nat.mul_le_mul_left _ (ha.trans (Nat.le_mul_of_pos_left _
    (Nat.succ_pos _)))
  unfold movement
  rw [mul_left_comm U M,add_right_comm,add_comm _ (M*_)]
  rw [add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ hh) (hu.trans (Nat.le_mul_of_pos_left _ (by decide)))

theorem fee {d : ℕ} (hd : d ≤ N) :
    charge (movement d M U B) ≤ ((M+2:ℕ):ℝ) * charge (volume k) := by
  have hh : (movement d M U B:ℝ) ≤ ((M+2:ℕ):ℝ) * volume k := by
    exact_mod_cast distance k hd
  unfold Reduction.loss
  rw [mul_left_comm ((M+2:ℕ):ℝ) (M:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mul_add,← mul_div_assoc]
  refine add_le_add (div_le_div_of_nonneg_right hh (by positivity)) ?_
  exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast (show 1 ≤ M+2 by omega))

noncomputable def loss :=
  ((M+2:ℕ):ℝ) * charge (volume k) + rate + rate

theorem preservation {d : ℕ} (hd : d ≤ N) :
    charge (movement d M U B) + rate + rate ≤ loss k :=
  add_le_add (add_le_add (fee k hd) le_rfl) le_rfl

end

theorem loss_small : negligible (fun i ↦ ENNReal.ofReal (loss i)) := by
  have hr := scaled rowPolynomial DiscreteGaussianTail.half_pow_negligible
  have hv := OuterLWE.small (x := volume) fun _ ↦ le_rfl
  simpa only [loss,rowPolynomial_eval,Polynomial.eval_add,Polynomial.eval_ofNat] using
    negligible_ofReal_add (negligible_ofReal_add (scaled (rowPolynomial+2) hv) hr) hr

/-! ## A circuit bound for the change of modulus -/

section
variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "q" => modulus k
local notation "W" => width k
local notation "J" => FreeSet.index k
local notation "w" => width (FreeSet.index k)
local notation "B" => narrowPrecision (FreeSet.index k)
local notation "V" => modulus (FreeSet.index k)
local notation "χ" => noise k
local notation "η" => narrow (FreeSet.index k)
local notation "R" => radiusAt k
variable {d : ℕ}
local notation "SmallBatch" => BatchTranscript (ZMod (modulus (FreeSet.index k))) d (count k)
local notation "BigBatch" => BatchTranscript (ZMod (modulus k)) d (count k)
local notation "Reader" => BatchTranscript (ZMod (modulus k)) d (count k) → ProbComp Bool
local notation "lifted" F:arg => NativeResize.liftTest (padding k (FreeSet.index k)) (noise k) F
local notation "budget" P:arg => Polynomial.eval k (NativeResize.overhead P)

theorem overhead (hd : d ≤ N) (P : Polynomial ℕ) {F : Reader}
    (hf : Mixture (batch q d M W) F (P.eval k)) :
    Mixture (batch V d M w) (lifted F) (budget P) := by
  have h : w ≤ W := (IntervalTriangle.widths k).2.2
  have hh : Mixture (batch q d M (W-w+w)) F (P.eval k) := by rwa [Nat.sub_add_cancel h]
  have hm := NativeResize.mixture (r := M) (l := W-w) rfl (show V = 2^w by unfold modulus; rfl)
    (OuterLWE.split k (FreeSet.below_outer k)) χ hh
  rw [Nat.sub_add_cancel h] at hm
  have he : budget P = gates N M M W W + P.eval k := by
    simp only [NativeResize.overhead,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
      Polynomial.eval_X,Polynomial.eval_one,Polynomial.eval_ofNat,size_eq,rowPolynomial_eval]
    rfl
  have hg : gates d M M w W + P.eval k ≤ budget P := by
    rw [he]
    unfold gates adder
    gcongr
  obtain ⟨I,hI,p,f,hp,hs,hu,ha⟩ := hm
  exact ⟨I,hI,p,f,hp,hs,fun i ↦ (hu i).budget hg,ha⟩

noncomputable def deviation (F : Reader) (s : Bits d) :=
  |score (Tangent.Twin.fixed χ M s) F - score ($ᵗ BigBatch) F|

noncomputable def narrowGap (F : Reader) (s : Bits d) :=
  |score (Tangent.Twin.fixed η M s) (lifted F) - score ($ᵗ SmallBatch) (lifted F)|

theorem compare (hd : d ≤ N) (F : Reader) (s : Bits d) :
    deviation k F s ≤ loss k + narrowGap k F s := by
  have hq := OuterLWE.split k (FreeSet.below_outer k)
  have hr := NativeResize.real (r := M) hq R (retries k) F s η B (narrow_support_bound J)
  have hu := NativeResize.uniform (r := M) hq χ F
  have ha : Fintype.card (Recycle.Vec V d) ≤ V^(d+1) := by
    rw [Fintype.card_fun,Fintype.card_fin,ZMod.card,pow_succ]
    exact Nat.le_mul_of_pos_right _ (NeZero.pos _)
  have hb : Fintype.card (Recycle.Col V d) ≤ V^(d+1) := by
    rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,ZMod.card,pow_succ]
  rw [abs_sub_comm] at hr
  have ht := hr.trans (add_le_add le_rfl (hash k hd ha))
  have ht' := hu.trans (hash k hd hb)
  refine (abs_sub_le _ _ _).trans (le_trans (add_le_add ht
    ((abs_sub_le _ _ _).trans (add_le_add (le_refl (narrowGap k F s)) ht'))) ?_)
  rw [← add_assoc,add_right_comm]
  exact add_le_add (preservation k hd) le_rfl

end

end FormalProof4FHE.LWE.GSWOneCircular.OuterBlock
