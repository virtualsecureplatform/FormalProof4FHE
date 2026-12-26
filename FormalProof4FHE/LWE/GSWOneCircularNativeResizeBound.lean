import FormalProof4FHE.LWE.GSWOneCircularNativeResizeReal

/-! # A native binary LWE bound for smaller blocks at the fresh error law -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeResize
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

/-! ## Uniform bounds at the smaller security parameter -/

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

noncomputable def overhead (P : Polynomial ℕ) :=
  let t : Polynomial ℕ := (Polynomial.X+1)^2
  let a := t*(4*t+2)
  (size+1)*rowPolynomial*t*(rowPolynomial*a+a)+P

noncomputable def budget (P : Polynomial ℕ) := (overhead P).comp (Polynomial.X^2)

theorem gate_bound (hk : ok) (P : Polynomial ℕ) :
    gates D R M w W + P.eval k ≤ (budget P).eval idx := by
  have hc : R ≤ M := by simpa only [rowPolynomial_eval] using poly_mono rowPolynomial hk
  have hn : D ≤ N := by simpa only [size_eq] using poly_mono size hk
  have hw : w ≤ W := Nat.pow_le_pow_left (Nat.succ_le_succ hk) _
  rw [budget,Polynomial.eval_comp,Polynomial.eval_pow,Polynomial.eval_X]
  refine le_trans ?_ (poly_mono (overhead P) (show k ≤ idx^2 by have := square_bound k; omega))
  have he : (overhead P).eval k = gates N M M W W + P.eval k := by
    simp only [overhead,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,
      Polynomial.eval_one,Polynomial.eval_ofNat,size_eq,rowPolynomial_eval]
    rfl
  rw [he]
  unfold gates adder
  gcongr

theorem compile (hk : ok) (P : Polynomial ℕ) {F : Reader}
    (hf : Mixture LargeWires F (P.eval k)) :
    Mixture SmallWires (liftTest U (fresh k) F) ((budget P).eval idx) := by
  have h : w ≤ W := Nat.pow_le_pow_left (Nat.succ_le_succ hk) _
  have hh : Mixture (batch q D M (W-w+w)) F (P.eval k) := by rwa [Nat.sub_add_cancel h]
  have hm := mixture (r := R) (l := W-w) rfl (show V = 2^w by unfold modulus; rfl)
    (modulus_split k hk) (fresh k) hh
  rw [Nat.sub_add_cancel h] at hm
  obtain ⟨I,hI,p,f,hp,hs,hg,he⟩ := hm
  exact ⟨I,hI,p,f,hp,hs,fun i ↦ (hg i).budget (gate_bound k hk P),he⟩

noncomputable def loss := Reduction.loss M (wideRadius k) (retries k) (movement D R U B)

noncomputable def allowance : Polynomial ℕ := 1 + rowPolynomial*(Polynomial.X+1)^4 + size

theorem movement_le (hk : ok) :
    movement D R U B ≤ (allowance.eval k+1) * (narrowPrecision k + GSWOneCircular.weight k) := by
  have hp : U ≤ GSWOneCircular.weight k := by
    have hw : 2*scale k ≤ w := by
      have := square_bound k
      exact le_trans (by unfold scale; omega : 2*scale k ≤ idx^2)
        (Nat.pow_le_pow_left (Nat.le_succ _) 2)
    exact Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left hw _)
  have hc : R ≤ M := by simpa only [rowPolynomial_eval] using poly_mono rowPolynomial hk
  have hn : D ≤ N := by simpa only [size_eq] using poly_mono size hk
  have ht : B ≤ (k+1)^4 := Nat.pow_le_pow_left (Nat.succ_le_succ hk) _
  have he : movement D R U B = (1+R*B+D)*U := by unfold movement; ring
  rw [he]
  refine Nat.mul_le_mul (le_trans ?_ (Nat.le_succ _)) (hp.trans (Nat.le_add_left _ _))
  simp only [allowance,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_one,Polynomial.eval_X,size_eq,rowPolynomial_eval]
  gcongr

theorem loss_small : negligible (fun i ↦ ENNReal.ofReal (loss i)) := by
  let f (i : ℕ) := if atRoot i ≤ i then
    movement (dimension (atRoot i)) (count (atRoot i)) (padding i) (narrowPrecision (atRoot i))
    else 0
  have hf (i : ℕ) : f i ≤ (allowance.eval i+1) * (narrowPrecision i + GSWOneCircular.weight i) := by
    unfold f
    split
    · exact movement_le i (by assumption)
    exact Nat.zero_le _
  refine negligible_of_eventuallyLE ?_ (Mask.Transport.Flood.loss_negligible f allowance hf)
  filter_upwards [smaller] with i hi
  simp only [f,loss,ite_eq_left hi,le_refl]

noncomputable def hashCost := (M:ℝ) * (1/2:ℝ)^idx

theorem hash_bound {x : ℕ} (h : x ≤ V^(D+1)) : Recycle.cost R M x ≤ hashCost k := by
  have hh : x * 2^(2*idx) ≤ 2^R := by
    refine (Nat.mul_le_mul_right _ h).trans ((masking_cardinality_margin idx).trans ?_)
    apply Nat.pow_le_pow_right (by decide)
    unfold count errorCount
    omega
  have hu : (x:ℝ) * (2:ℝ)^(2*idx) ≤ 2^R := by exact_mod_cast hh
  unfold hashCost Recycle.cost
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply le_trans (div_le_self (Real.sqrt_nonneg _) (by norm_num : (1:ℝ) ≤ 2))
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  rw [← pow_mul,mul_comm idx 2,div_pow,one_pow,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact hu

theorem hash_small : negligible (fun i ↦ ENNReal.ofReal (hashCost i)) := by
  simpa only [hashCost,rowPolynomial_eval] using scaled rowPolynomial
    (index_negligible DiscreteGaussianTail.half_pow_negligible)

end

/-! ## Fresh LWE with a label of a block of secret bits -/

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
local notation "trial" => Tangent.Twin.fixed (fresh k) (count k)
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
  |score (lowTrial s) (liftTest U (fresh k) F) - score lowUnif (liftTest U (fresh k) F)|

theorem lift_bound (hk : ok) (F : Reader) (s : Ks) :
    deviation k F s ≤ (loss k + hashCost k) + (minor k F s + hashCost k) := by
  have hr := real (r := R) (modulus_split k hk) (wideRadius k) (retries k) F s
    (narrow idx) B (narrow_support_bound idx)
  have hu := uniform (n := D) (r := R) (modulus_split k hk) (fresh k) F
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
  obtain ⟨ε,he,h⟩ := NativePad.short_secure hl (budget P) A
  refine ⟨_,negligible_ofReal_add (negligible_ofReal_add loss_small hash_small)
    (negligible_ofReal_add (index_negligible he) hash_small),?_⟩
  filter_upwards [smaller] with i hi
  intro L hL hJ z F hf
  have hj : J.eval i ≤ A.eval (atRoot i) := by
    unfold A
    rw [Polynomial.eval_comp,Polynomial.eval_pow,Polynomial.eval_X]
    exact poly_mono J (by have := square_bound i; omega)
  have ha := h _ L (hJ.trans hj) z (fun l ↦ liftTest (padding i) (fresh i) (F l))
    (fun l ↦ compile i hi P (hf l))
  refine (Finset.expect_le_expect (s := Finset.univ) (fun s _ ↦ lift_bound i hi (F (z s)) s)).trans ?_
  simp only [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty]
  exact add_le_add le_rfl (add_le_add ha le_rfl)

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeResize
