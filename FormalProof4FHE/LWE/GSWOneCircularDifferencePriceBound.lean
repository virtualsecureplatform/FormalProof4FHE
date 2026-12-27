import FormalProof4FHE.LWE.GSWOneCircularNativeResizePartial
import FormalProof4FHE.LWE.GSWOneCircularNativeDoubleTransfer

/-! # A native binary LWE block with room for response doubling -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.DifferencePrice
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow observe blank)
open Extrapolate (score)

open NativeBias (uniform_average iid_average)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open TFHE.NoiseBounds
open Mini.Remix (atRoot smaller square_bound poly_mono index_negligible)
open HelperEntropy (padding modulus_split high)
open LeftoverHash (binarySubsetSum)

open NativeResize (movement gate_bound liftTest mixture hashCost hash_bound
  hash_small)
open NativeDouble (noise)

section

variable (k : ℕ)
local notation "idx" => atRoot k
local notation "D" => dimension (atRoot k)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => count (atRoot k)
local notation "U" => padding k
local notation "V" => modulus (atRoot k)
local notation "q" => modulus k
local notation "w" => width (atRoot k)
local notation "W" => width k
local notation "SmallWires" => HelperEntropy.signals (atRoot k)
local notation "LargeWires" => batch (modulus k) (dimension (atRoot k)) (count k) (width k)
local notation "Reader" => BatchTranscript (ZMod (modulus k)) (dimension (atRoot k)) (count k) →
  ProbComp Bool
local notation "B" => narrowPrecision (atRoot k)
local notation "ok" => atRoot k ≤ k
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

theorem compile (hk : ok) (P : Polynomial ℕ) {F : Reader}
    (hf : Mixture LargeWires F (P.eval k)) :
    Mixture SmallWires (liftTest U (noise k) F) ((NativeResize.budget P).eval idx) := by
  have h : w ≤ W := Nat.pow_le_pow_left (Nat.succ_le_succ hk) _
  have hh : Mixture (batch q D M (W-w+w)) F (P.eval k) := by rwa [Nat.sub_add_cancel h]
  have hm := mixture (r := R) (l := W-w) rfl (show V = 2^w by unfold modulus; rfl)
    (modulus_split k hk) (noise k) hh
  rw [Nat.sub_add_cancel h] at hm
  obtain ⟨I,hI,p,f,hp,hs,hg,he⟩ := hm
  exact ⟨I,hI,p,f,hp,hs,fun i ↦ (hg i).budget (gate_bound k hk P),he⟩

noncomputable def loss := Reduction.loss M (NativeDouble.radius k) (retries k) (movement D R U B)

theorem movement_price (hk : ok) :
    movement D R U B ≤ padding k * NativeResize.allowance.eval k := by
  have hc : R ≤ M := by simpa only [rowPolynomial_eval] using poly_mono rowPolynomial hk
  have hn : D ≤ N := by simpa only [size_eq] using poly_mono size hk
  have ht : B ≤ (k+1)^4 := Nat.pow_le_pow_left (Nat.succ_le_succ hk) _
  have he : movement D R U B = (1+R*B+D)*U := by unfold movement; ring
  rw [he,mul_comm U]
  refine Nat.mul_le_mul_right _ ?_
  simp only [NativeResize.allowance,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_one,Polynomial.eval_X,size_eq,rowPolynomial_eval]
  gcongr

theorem loss_bound (hk : ok) : loss k ≤
    (((rowPolynomial*(NativeResize.allowance+2)).eval k:ℕ):ℝ) * (1/2:ℝ)^idx := by
  have hu : 0 < (padding k:ℝ) := by unfold padding; positivity
  have hw : (movement D R U B:ℝ) ≤ (padding k:ℝ) * ((NativeResize.allowance.eval k:ℕ):ℝ) := by
    exact_mod_cast movement_price k hk
  have ht : (1/2:ℝ)^retries k ≤ (1/2:ℝ)^idx :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (hk.trans (parameter_le_retries k))
  rw [loss,Reduction.loss,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_ofNat,
    rowPolynomial_eval,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,mul_assoc,add_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left ht (by norm_num))
  calc
    _ ≤ ((padding k:ℝ) * ((NativeResize.allowance.eval k:ℕ):ℝ)) / (NativeDouble.radius k:ℝ) :=
      (div_le_div_of_nonneg_right hw (by positivity)).trans
        (div_le_div_of_nonneg_left (by positivity)
          (by simp only [NativeDouble.radius,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]; positivity)
          (by linarith [Nat.cast_nonneg (α := ℝ) (NativeDouble.radius k)]))
    _ = _ := by
      simp only [NativeDouble.radius,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,div_pow,one_pow]
      field_simp

theorem loss_small : negligible (fun i ↦ ENNReal.ofReal (loss i)) := by
  refine negligible_of_eventuallyLE ?_ (scaled (rowPolynomial*(NativeResize.allowance+2))
    (index_negligible DiscreteGaussianTail.half_pow_negligible))
  filter_upwards [smaller] with i hi
  exact ENNReal.ofReal_le_ofReal (loss_bound i hi)

end

/-! ## Intermediate LWE with a label of a block of secret bits -/

section

variable (k : ℕ)
local notation "idx" => atRoot k
local notation "D" => dimension (atRoot k)
local notation "R" => count (atRoot k)
local notation "U" => padding k
local notation "V" => modulus (atRoot k)
local notation "Reader" => BatchTranscript (ZMod (modulus k)) (dimension (atRoot k)) (count k) →
  ProbComp Bool
local notation "lowTrial" => Tangent.Twin.fixed (narrow (atRoot k)) (count (atRoot k))
local notation "trial" => Tangent.Twin.fixed (noise k) (count k)
local notation "lowUnif" => ($ᵗ HelperEntropy.Observation (atRoot k))
local notation "unif" => ($ᵗ (BatchTranscript (ZMod (modulus k)) (dimension (atRoot k)) (count k)))
local notation "B" => narrowPrecision (atRoot k)
local notation "Ks" => Bits (dimension (atRoot k))
local notation "ok" => atRoot k ≤ k
local notation "col" => Recycle.Col (modulus (atRoot k)) (dimension (atRoot k))
local notation "vec" => Recycle.Vec (modulus (atRoot k)) (dimension (atRoot k))
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

noncomputable def deviation (F : Reader) (s : Ks) := |score (trial s) F - score unif F|

noncomputable def minor (F : Reader) (s : Ks) :=
  |score (lowTrial s) (liftTest U (noise k) F) - score lowUnif (liftTest U (noise k) F)|

theorem lift_bound (hk : ok) (F : Reader) (s : Ks) :
    deviation k F s ≤ (loss k + hashCost k) + (minor k F s + hashCost k) := by
  have hr := NativeResize.real (r := R) (modulus_split k hk) (NativeDouble.radius k) (retries k) F s
    (narrow idx) B (narrow_support_bound idx)
  have hu := NativeResize.uniform (n := D) (r := R) (modulus_split k hk) (noise k) F
  have ha : Fintype.card vec ≤ V^(D+1) := by
    rw [Fintype.card_fun,Fintype.card_fin,ZMod.card]
    exact Nat.pow_le_pow_right (NeZero.pos V) (Nat.le_succ _)
  have hb : Fintype.card col ≤ V^(D+1) := by
    rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,ZMod.card,pow_succ]
  rw [abs_sub_comm] at hr
  exact (abs_sub_le _ _ _).trans (add_le_add (hr.trans (add_le_add le_rfl (hash_bound k ha)))
    ((abs_sub_le _ _ _).trans (add_le_add le_rfl (hu.trans (hash_bound k hb)))))

theorem labeled (hl : Hard dimension) (P J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (L : Type) [Fintype L], Fintype.card L ≤ J.eval i →
        ∀ (z : Bits (dimension (atRoot i)) → L)
          (F : L → BatchTranscript (ZMod (modulus i)) (dimension (atRoot i)) (count i) → ProbComp Bool),
          (∀ l, Mixture (batch (modulus i) (dimension (atRoot i)) (count i) (width i))
            (F l) (P.eval i)) →
          (𝔼 s, deviation i (F (z s)) s) ≤ ε i := by
  let A := J.comp (Polynomial.X^2)
  obtain ⟨ε,he,h⟩ := NativePad.short_secure hl (NativeResize.budget P) A
  refine ⟨_,negligible_ofReal_add (negligible_ofReal_add loss_small hash_small)
    (negligible_ofReal_add (index_negligible he) hash_small),?_⟩
  filter_upwards [smaller] with i hi
  intro L hL hJ z F hf
  have hj : J.eval i ≤ A.eval (atRoot i) := by
    unfold A
    rw [Polynomial.eval_comp,Polynomial.eval_pow,Polynomial.eval_X]
    exact poly_mono J (by have := square_bound i; omega)
  have ha := h _ L (hJ.trans hj) z (fun l ↦ liftTest (padding i) (noise i) (F l))
    (fun l ↦ compile i hi P (hf l))
  refine (Finset.expect_le_expect (s := Finset.univ) (fun s _ ↦ lift_bound i hi (F (z s)) s)).trans ?_
  simp only [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty]
  exact add_le_add le_rfl (add_le_add ha le_rfl)

end

section

open NativeBlock (Price Few pad pad_gate pad_real pad_fair Apart Consistent)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open NativeNoisy (length base hint test rate)
open NativeHints (translated)
open NativeShift (shifted shift_blank)
theorem pricing (hl : Hard dimension) (P J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, 0 ≤ ε i ∧
        Price i (noise i) (dimension (atRoot i)) (P.eval i) (J.eval i) (ε i) := by
  obtain ⟨ε,he,h⟩ := labeled hl (queryPoly P) J
  refine ⟨fun i ↦ max (ε i) 0,?_,?_⟩
  · simpa using he
  filter_upwards [h] with i hi
  refine ⟨le_max_right _ _,?_⟩
  intro e b L hL hj z F hf
  have hu := hi L hj z (fun l ↦ pad i e b (F l)) (fun l ↦ pad_gate i e b _ P (hf l))
  refine le_trans (le_of_eq (Finset.expect_congr rfl ?_)) (hu.trans (le_max_left _ _))
  intro a _
  exact congrArg abs (congrArg₂ (· - ·) (pad_real i (noise i) e b a (F (z a)))
    (pad_fair i e b (F (z a))))

end

end FormalProof4FHE.LWE.GSWOneCircular.DifferencePrice
