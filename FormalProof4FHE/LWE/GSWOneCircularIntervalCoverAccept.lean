import FormalProof4FHE.LWE.GSWOneCircularIntervalCoverCorrection

/-! # Checking a modular coefficient matrix with a bounded integer accumulator -/

open OracleComp
open scoped FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.IntervalCover.Circuit.Gates.Accept
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open Gates.Correction Gates.Plan
open Tensor.Frame (imageAt reduce build)
open Recycle (rows)
open Fraction (Index)

variable {X : Type} {S : Signals X} {q n r w a l : ℕ} [NeZero q]

def magCost (w a : ℕ) := a + w*(a+w+(a+scaleCost w)+1) + adder w

theorem magnitude (hq : q = 2^w) {f : X → ZMod q} (hf : Has S w f a) :
    Has S w (fun x ↦ ((f x).valMinAbs.natAbs : ZMod q)) (magCost w a) := by
  have he (x : X) : ((f x).valMinAbs.natAbs : ZMod q) =
      f x + (if decide (q/2+1 ≤ (f x).val) then (-2:ZMod q)*f x else 0) := by
    rw [ZMod.natCast_natAbs_valMinAbs]
    by_cases h : (f x).val ≤ q/2
    · simp [h,show ¬q/2+1 ≤ (f x).val by omega]
    simp [h,show q/2+1 ≤ (f x).val by omega]
    ring
  simp only [he]
  exact plus hq hf (Gates.Validation.select (Gates.Validation.threshold hq hf (q/2+1))
    (times hq hf (-2)))

def extendCost (w l a : ℕ) := w*(l*(a+0+1)+adder l)

theorem widen (hq : q = 2^w) {f : X → ZMod q} (hf : Has S w f a) (l : ℕ) :
    Has S l (fun x ↦ ((f x).val : ZMod (2^l))) (extendCost w l a) := by
  have bitAt (i : Fin w) : Builds S {fun x ↦ (word w (f x)).getLsbD i.val} a := by
    simpa only [add_zero] using Builds.series hf
      (.wires (Set.singleton_subset_iff.mpr ⟨i,rfl⟩ :
        {fun x ↦ (word w (f x)).getLsbD i.val} ⊆ wires w f))
  have he (x : X) : ((f x).val : ZMod (2^l)) =
      ∑ i : Fin w, if (word w (f x)).getLsbD i.val then (2:ZMod (2^l))^i.val else 0 := by
    have h (j : ℕ) (hj : j ≤ w) : (((f x).val % 2^j : ℕ) : ZMod (2^l)) =
        ∑ i ∈ Finset.range j, if (word w (f x)).getLsbD i then (2:ZMod (2^l))^i else 0 := by
      induction j with
      | zero => simp [Nat.mod_one]
      | succ j ih =>
        rw [Finset.sum_range_succ,← ih (by omega),pow_succ,Nat.mod_mul,Nat.cast_add]
        have ht : (word w (f x)).getLsbD j = decide ((f x).val / 2^j % 2 = 1) := by
          rw [word,BitVec.getLsbD_ofNat,Nat.testBit_eq_decide_div_mod_eq]
          simp [show j < w by omega]
        rw [ht]
        rcases Nat.mod_two_eq_zero_or_one ((f x).val / 2^j) with h'|h' <;> simp [h']
    have ht := h w le_rfl
    rw [← Fin.sum_univ_eq_sum_range (fun i ↦
      if (word w (f x)).getLsbD i then (2:ZMod (2^l))^i else 0) w] at ht
    simpa only [← hq,Nat.mod_eq_of_lt (f x).val_lt] using ht
  simp only [he]
  have ht := Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.sum
    (show 2^l = 2^l by rfl) _
    (fun i ↦ Gates.Validation.select (bitAt i) (constant ((2:ZMod (2^l))^i.val))) Finset.univ
  rw [Finset.card_univ,Fintype.card_fin] at ht
  exact ht

def model (H : Index r → ZMod q) : Tensor.Frame.Plan r 0 :=
  ⟨fun t ↦ (H t).valMinAbs,Fin.elim0,Fin.elim0,1⟩

omit [NeZero q] in
theorem reduced (H : Index r → ZMod q) (t : Index r) :
    reduce (model H) t = (H t).valMinAbs := by simp [reduce,model]

variable (M : Matrix (Fin n) (Fin r) (ZMod q)) (H : Index r → ZMod q)
    (u v : Fin n) (W E : ℕ)

def score :=
  (∑ t, (H t).valMinAbs.natAbs) * (E*E) +
    (∑ i, ∑ j, (discrepancy (rows.symm M) (model H) u v W i j).val) + (1+n)

def bits (w n r E : ℕ) := w + (r*r*(E*E)+n*n+(1+n))

theorem fits (hq : q = 2^w) : score M H u v W E < 2^bits w n r E := by
  have h1 : ∑ t, (H t).valMinAbs.natAbs ≤ r*r*q := by
    simpa [Fraction.Index] using Finset.sum_le_sum (s := Finset.univ)
      (fun t _ ↦ (ZMod.natAbs_valMinAbs_le (H t)).trans (Nat.div_le_self q 2))
  have h2 : (∑ i, ∑ j, (discrepancy (rows.symm M) (model H) u v W i j).val) ≤ n*n*q := by
    refine le_trans (b := ∑ _ : Fin n, ∑ _ : Fin n, q) ?_ (by simp [mul_assoc])
    exact Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ (ZMod.val_lt _).le
  unfold bits score
  rw [pow_add,← hq]
  refine lt_of_le_of_lt ?_ (Nat.mul_lt_mul_of_pos_left (Nat.lt_two_pow_self) (NeZero.pos q))
  nlinarith [Nat.mul_le_mul_right (E*E) h1, Nat.mul_le_mul_right (1+n) (NeZero.pos q)]

def discCost (r w a : ℕ) := r*r*(mulCost w a (mulCost w 0 0) + adder w) + adder w

def totalCost (n r w l a : ℕ) :=
  r*r*(extendCost w l (magCost w a) + adder l) + scaleCost l +
    n*(n*(extendCost w l (discCost r w a) + adder l) + adder l) + adder l + adder l

local notation "Raw" => BatchTranscript (ZMod q) n r

variable (F : Matrix (Fin n) (Fin r) (ZMod q) → Fraction.Index r → ZMod q)
    (hf : ∀ t, Has (batch q n r w) w (fun x ↦ F x.1 t) a)

include hf in
theorem accumulate (hq : q = 2^w) (l : ℕ) :
    Has (batch q n r w) l (fun x ↦ (score x.1 (F x.1) u v W E : ZMod (2^l)))
      (totalCost n r w l a) := by
  have hl : 2^l = 2^l := rfl
  have hm (t : Index r) : Has (batch q n r w) l
      (fun x ↦ ((F x.1 t).valMinAbs.natAbs : ZMod (2^l))) (extendCost w l (magCost w a)) := by
    have hv (z : ZMod q) : (z.valMinAbs.natAbs : ZMod q).val = z.valMinAbs.natAbs := by
      rw [ZMod.val_natCast,Nat.mod_eq_of_lt]
      have := ZMod.natAbs_valMinAbs_le z
      have := NeZero.pos q
      omega
    simpa only [hv] using widen hq (magnitude hq (hf t)) l
  have hd (i j : Fin n) := discrepancy_size u v W hq (fun M ↦ model (F M))
    (a := a) (fun t ↦ by simpa only [reduced,ZMod.coe_valMinAbs] using hf t) i j
  have h1 := Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.sum hl _ hm Finset.univ
  have h2 := Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.sum hl _
    (fun i ↦ Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.sum hl _
      (fun j ↦ widen hq (hd i j) l) Finset.univ) Finset.univ
  simp only [Finset.card_univ,Fraction.Index,Fintype.card_prod,Fintype.card_fin] at h1 h2
  simp only [score,Nat.cast_add,Nat.cast_sum,Nat.cast_mul,Nat.cast_one]
  simp_rw [mul_comm _ ((E : ZMod (2^l))*E)]
  exact (plus hl (plus hl (times hl h1 _) h2) (constant _)).budget
    (by unfold totalCost discCost scaleCost; omega)

def testCost (n r w a E : ℕ) :=
  totalCost n r w (bits w n r E) a + bits w n r E + 1

include hf in
theorem compare (hq : q = 2^w) (T : ℕ) :
    Builds (batch q n r w) {fun x ↦ decide (score x.1 (F x.1) u v W E ≤ T)}
      (testCost n r w a E) := by
  let l := bits w n r E
  have ht := Gates.Validation.threshold (show 2^l = 2^l by rfl)
    (accumulate u v W E F hf hq l) (T+1)
  have he (x : Raw) : decide (score x.1 (F x.1) u v W E ≤ T) =
      (!decide (T+1 ≤ (score x.1 (F x.1) u v W E : ZMod (2^l)).val)) := by
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt (fits _ _ _ _ _ _ hq)]
    apply Bool.eq_iff_iff.mpr
    simp
  simp only [he]
  exact combine ht (.constant _ false) fun y _ ↦ !y

theorem minimal (z : ℤ) : (z : ZMod q).valMinAbs.natAbs ≤ z.natAbs := by
  have h (t : ℕ) : (t : ZMod q).valMinAbs.natAbs ≤ t := by
    rw [ZMod.valMinAbs_natAbs_eq_min,ZMod.val_natCast]
    exact (min_le_left _ _).trans (Nat.mod_le _ _)
  rcases z.natAbs_eq with he|he
  · conv_lhs => rw [he,Int.cast_natCast]
    exact h _
  · have hz : z = -(z.natAbs : ℤ) := by omega
    conv_lhs => rw [hz,Int.cast_neg,Int.cast_natCast,ZMod.natAbs_valMinAbs_neg]
    exact h _

theorem same_correction {m : ℕ} (P : Tensor.Frame.Plan r m) (b : Fin r → ZMod q) :
    Fraction.correction (M,b)
      (build (rows.symm M) (model (fun t ↦ (reduce P t : ZMod q))) u v W) =
    Fraction.correction (M,b) (build (rows.symm M) P u v W) := by
  have hc {d : ℕ} (L : Tensor.Frame.Plan r d) : High (build (rows.symm M) L u v W) :=
    ⟨fun _ ↦ rfl,rfl⟩
  apply Prod.ext
  · funext i
    rw [mask_eq _ _ (hc _),mask_eq _ _ (hc _)]
    simp only [build,reduced,ZMod.coe_valMinAbs]
  · rw [body_eq _ _ (hc _),body_eq _ _ (hc _)]
    simp only [build,reduced,ZMod.coe_valMinAbs]

theorem preserve {m : ℕ} (P : Tensor.Frame.Plan r m) (T : ℕ)
    (h : Fraction.Pass (M,0) (build (rows.symm M) P u v W) u v W E T) :
    Fraction.Pass (M,0)
      (build (rows.symm M) (model (fun t ↦ (reduce P t : ZMod q))) u v W) u v W E T := by
  have he (i j : Fin n) :
      discrepancy (rows.symm M) (model (fun t ↦ (reduce P t : ZMod q))) u v W i j =
        discrepancy (rows.symm M) P u v W i j := by
    simp only [discrepancy,imageAt,reduced,ZMod.coe_valMinAbs]
  have hm := (pass_iff (rows.symm M) P u v W E T).mp h
  apply (pass_iff (rows.symm M) _ u v W E T).mpr
  simp only [he,reduced]
  exact le_trans (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.mul_le_mul_right _ (Finset.sum_le_sum fun _ _ ↦ minimal _)) _) _) hm

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tensor (widthPoly width_eval)
open Tensor.Frame.Systematic (dimPoly dim_eval)

noncomputable def testPoly (B : Polynomial ℕ) :=
  let w := (Polynomial.X+1)^2
  let E := (Polynomial.X+1)^4
  let n := dimPoly
  let r := widthPoly
  let l := w+(r*r*(E*E)+n*n+(1+n))
  let add := fun x : Polynomial ℕ ↦ x*(4*x+2)
  let sc := fun x ↦ x*(2*add x)
  let mul := fun x y ↦ w*(w*(x+(y+sc w)+1)+add w)
  let dc := r*r*(mul B (mul 0 0)+add w)+add w
  let mc := B+w*(B+w+(B+sc w)+1)+add w
  let ext := fun x ↦ w*(l*(x+0+1)+add l)
  r*r*(ext mc + add l) + sc l +
    n*(n*(ext dc + add l)+add l) + add l + add l + l + 1

local notation "R" => Tensor.width

theorem test_eval (B : Polynomial ℕ) (k : ℕ) :
    (testPoly B).eval k = testCost (dimension k) (R k) (width k) (B.eval k)
      (narrowPrecision k) := by
  simp only [testPoly,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_one,
    Polynomial.eval_ofNat,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_zero,
    width_eval,dim_eval]
  rfl

abbrev Coefficients := ∀ k, Fraction.Masks k (R k) → Fraction.Index (R k) → ZMod (modulus k)

variable (D : Coefficients)

def issue (k : ℕ) (A : Fraction.Masks k (R k)) :=
  build (rows.symm A) (model (D k A)) (first k) (second k) (2^levelAt k)

def SmallDigits : Prop :=
  ∃ B : Polynomial ℕ, ∀ᶠ k in Filter.atTop, ∀ t : Fraction.Index (R k),
    Has (src k (R k)) (width k) (fun x ↦ D k x.1 t) (B.eval k)

theorem certificate (hs : SmallDigits D) : CertificateSize (rows := R) (issue D) := by
  obtain ⟨B,hb⟩ := hs
  constructor
  · refine ⟨testPoly B,?_⟩
    filter_upwards [hb] with k hk
    rw [test_eval]
    have ht := compare (first k) (second k) (2^levelAt k) (narrowPrecision k)
      (D k) hk (show modulus k = 2^width k by unfold modulus; rfl) (precision k)
    unfold src
    convert ht using 2
    funext x
    apply decide_eq_decide.mpr
    simpa only [passes,issue,score,reduced,Equiv.apply_symm_apply] using
      pass_iff (rows.symm x.1) (model (D k x.1)) (first k) (second k)
        (2^levelAt k) (narrowPrecision k) (precision k)
  · apply correction_size _ (fun _ _ ↦ ⟨fun _ ↦ rfl,rfl⟩)
    refine ⟨B,?_⟩
    filter_upwards [hb] with k hk
    intro t
    simpa only [issue,build,reduced,ZMod.coe_valMinAbs] using hk t

theorem circular_of_coefficients (P : Polynomial ℕ) (O : ∀ k, ViewObserver k)
    {B : Polynomial ℕ} (hl : HardAt (fun k ↦ trials P k * R k)) (hd : Small O B)
    (hp : ∀ᶠ k in Filter.atTop, 1 ≤ ((P.eval k : ℕ) : ℝ) * passRate (issue D) k)
    (hs : SmallDigits D) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (noise k) (O k))) :=
  Gates.Plan.circular_of_certificates (issue D) P O hl hd hp (certificate D hs)

section Transfer
open Tensor.Frame Tensor.Frame.Assemble Tensor.Frame.Uniform

noncomputable def outputs (G : Search) : Coefficients :=
  fun k M t ↦ (reduce (Pivot.proposal (buildMatrix G) k M) t : ZMod (modulus k))

theorem rate_bound (G : Search) (k : ℕ) (h : Assemble.fits G k) :
    share G k ≤ 2 * (passRate (issue (outputs G)) k + ((2:ℝ)^k)⁻¹) := by
    refine (share_le G k h).trans (mul_le_mul_of_nonneg_left
      ((Pivot.comparison (buildMatrix G) k).trans (add_le_add ?_ le_rfl)) (by norm_num))
    refine (Tensor.Frame.rate_le _ k).trans ?_
    apply ENNReal.toReal_mono probEvent_ne_top
    apply probEvent_mono
    intro M _ hm
    exact preserve M (first k) (second k) (2^levelAt k) (narrowPrecision k)
      (Pivot.proposal (buildMatrix G) k M) (precision k) hm


variable (M P : Polynomial ℕ)
  (L : ∀ k, Solver (modulus k) (dimension k) (M.eval k)) (cap : ℕ → ℕ)

theorem enough (hf : ∀ᶠ k in Filter.atTop, Assemble.fits (searchAt M P L cap) k)
    (hp : ∀ᶠ k in Filter.atTop, frequent (L k) (cap k) (P.eval k)) :
    ∀ᶠ k in Filter.atTop, 1 ≤ (8:ℝ) * passRate (issue (outputs (searchAt M P L cap))) k := by
  filter_upwards [hf,hp,eventually_polynomial_lt (2*(4*M+2)),Filter.eventually_ge_atTop 3]
    with k hfit hh hk h3
  have he : (2:ℝ)*(4*((M.eval k:ℕ):ℝ)+2) ≤ 2^k := by
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat] at hk
    exact_mod_cast hk.le
  have hl : (4*((M.eval k:ℕ):ℝ)+2)*((2:ℝ)^k)⁻¹ ≤ 1/2 := by
    rw [← div_eq_mul_inv,div_le_iff₀ (by positivity)]
    linarith
  have ht : ((2:ℝ)^k)⁻¹ ≤ 1/8 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num)
      (by rw [show (8:ℝ) = 2^3 by norm_num]; exact pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h3)
  linarith only [hl,ht,share_bound_at M P L cap k hh,rate_bound _ k hfit]

end Transfer

section Planted
open Tensor.Frame Tensor.Frame.Uniform Tensor.Frame.Systematic Tensor.Frame.Divisor
open Tensor.Frame.Target Tensor.Frame.Target.Planted

variable (P : Polynomial ℕ)
  (A : ∀ k, Target.Input (d k) (dimension k) (widthPoly.eval k) →
    Proposal (dimension k) (widthPoly.eval k))

noncomputable def searchFor :=
  searchAt (dimPoly+(dimPoly+widthPoly)) (penalty P)
    (liftedAt (dimPoly+(dimPoly+widthPoly)) (dimPoly+Planted.budget)
      (solverAt (dimPoly+widthPoly) (dimPoly+Planted.budget) (proposalAt widthPoly Planted.budget A)))
    (cap (dimPoly+(dimPoly+widthPoly)) (dimPoly+Planted.budget))

theorem planted_rate (hs : ∀ᶠ k in Filter.atTop, 2 ≤ ((P.eval k : ℕ) : ℝ) *
      Pr[= true | experiment (check (A k) (Planted.budget.eval k))].toReal) :
    ∀ᶠ k in Filter.atTop, 1 ≤ (8:ℝ) * passRate (issue (outputs (searchFor P A))) k := by
  unfold searchFor
  refine enough _ _ _ _ (fits_at _ _ _ _) ?_
  filter_upwards [Planted.success P A hs] with k h
  apply frequency
  simp only [penalty,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_one,dim_eval]
  apply resized
  apply padding _ (d := exponent (dimPoly+(dimPoly+widthPoly)) (dimPoly+Planted.budget) k)
    rfl (Divisor.positive _ _ _)
  exact wide (A k) (by rw [Polynomial.eval_add,dim_eval])
    (by rw [Tensor.dim_eq]; unfold scale; positivity) _ _ h

set_option maxHeartbeats 600000 in
theorem circular (O : ∀ k, ViewObserver k) {B : Polynomial ℕ}
    (hl : HardAt Gates.helpers) (hd : Small O B)
    (hs : ∀ᶠ k in Filter.atTop, 2 ≤ ((P.eval k : ℕ) : ℝ) *
      Pr[= true | experiment (check (A k) (Planted.budget.eval k))].toReal)
    (ht : DigitSize (certificateAt P A)) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (noise k) (O k))) := by
  refine circular_of_coefficients (outputs (searchFor P A)) 8 O hl hd ?_ ht
  simpa only [Polynomial.eval_ofNat,Nat.cast_ofNat] using planted_rate P A hs

end Planted
end FormalProof4FHE.LWE.GSWOneCircular.IntervalCover.Circuit.Gates.Accept
