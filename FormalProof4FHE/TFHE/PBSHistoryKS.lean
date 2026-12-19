module
public import FormalProof4FHE.TFHE.PBSHistoryPath
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

variable (s : Setup stock) (t : Twiddles) (R : RingTape) (r : RowWords)
  (a b : Tree) (reuse : Bool)
local notation "S" => withRing s R
local notation "B" => second reuse a b

theorem invariant (v : Vector) (W : SwitchMasks) :
    let V := translate S t r a B v W
    allowed s t R r a b reuse V = allowed s t R r a b reuse W ∧
      query S t r a B V = query S t r a B W := by
  let q := record S t r a B W
  have hh : ∀ c ∈ past S t r W a ++ past S t r W B, coeff c (direction q) = 0 :=
    (direction_exists q).choose_spec.1
  rw [List.forall_mem_append] at hh
  have ha := (preserve S t r W _ v a hh.1).2
  have hb := (preserve S t r W _ v B hh.2).2
  exact ⟨congrArg₂ (ready reuse) ha hb,congrArg Record.current (record_eq S t r a B v W)⟩

def tailEvent (q : ℚ) (W : SwitchMasks) :=
  allowed s t R r a b reuse W ∧ exceeds s (query S t r a B W) q r

def jointEvent (W : SwitchMasks) :=
  Free (record S t r a B W) ∧ mid s (observed S t r a B W) ∧
    tailEvent s t R r a b reuse (Wide.budget stock) W

theorem weighted :
    (𝔼 W, flag (jointEvent s t R r a b reuse W)) ≤
    (1/2^18) * 𝔼 W, flag (tailEvent s t R r a b reuse (Wide.budget stock) W) := by
  rw [average_shift (perm S t r a B),Finset.mul_expect]
  apply Finset.expect_le_expect
  intro W _
  simp only [perm,Equiv.ofBijective_apply,jointEvent,tailEvent,
    (invariant s t R r a b reuse _ W).1,(invariant s t R r a b reuse _ W).2,record_eq]
  by_cases h : Free (record S t r a B W)
  · by_cases hp : tailEvent s t R r a b reuse (Wide.budget stock) W
    · unfold tailEvent at hp
      simp only [hp,and_true,h,true_and,flag_true trivial,mul_one,observed_move S t r a B _ W h]
      exact (Fintype.expect_equiv (Equiv.addLeft (observed S t r a B W)) _
        (fun v => flag (mid s v)) (fun _ => rfl)).le.trans (mid_mean s)
    unfold tailEvent at hp
    simp only [hp,and_false,flag_false not_false,Fintype.expect_const,mul_zero]
    exact le_rfl
  simp only [h,false_and,flag_false not_false,Fintype.expect_const]
  exact mul_nonneg (by norm_num) (flag_nonneg _)

variable (rows : RowLaws stock) {bits : ℕ} {q : ℚ}

theorem choice_bound (p : Vector × Vector) (ok : fits bits q (addressProxy stock) = true) :
    (rowDist rows).real {w | ∃ z, exceeds s (possibilities s t R w a b reuse p z) q w} ≤
      2^22/2^(bits+1) := by
  rw [← (blend_law rows).hasLaw.measureReal_eq
    (p := fun w => ∃ z, exceeds s (possibilities s t R w a b reuse p z) q w)
    ((Set.to_countable _).measurableSet)]
  apply Gates.average _ _ (by positivity)
  intro x
  let A := fun z : PairIndex =>
    {u | exceeds s (possibilities s t R x a b reuse p z) q (blend x u)}
  refine (measureReal_mono ?_).trans ((measureReal_iUnion_fintype_le A).trans
    ((Finset.sum_le_sum (fun z _ => ks_fixed rows s t
      (possibilities s t R x a b reuse p z) x ok)).trans ?_))
  · rintro u ⟨z,hz⟩
    refine Set.mem_iUnion.mpr ⟨z,?_⟩
    simp only [possibilities,candidate_blend] at hz
    exact hz
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul]
  norm_num [div_eq_mul_inv]

abbrev Point := SwitchMasks × RowWords
def dist := (uniform SwitchMasks).prod (rowDist rows)
instance distProb : IsProbabilityMeasure (dist rows) := by unfold dist; infer_instance

theorem ks_bound (ok : fits bits q (addressProxy stock) = true) :
    (dist rows).real {w | tailEvent s t R w.2 a b reuse q w.1} ≤ 2^22/2^(bits+1) := by
  let g := fun w : (Vector × Vector) × RowWords =>
    ∃ z, exceeds s (possibilities s t R w.2 a b reuse w.1 z) q w.2
  refine (compare_draw (rowDist rows) _ g ?_).trans ?_
  · intro x
    exact joint_test s t R x a b reuse (fun ct => exceeds s ct q x)
  apply Gates.average _ _ (by positivity)
  exact fun p => choice_bound s t R a b reuse rows p ok

theorem moderate :
    (dist rows).real {w | jointEvent s t R w.2 a b reuse w.1} ≤ 1/2^48 := by
  have hok : fits 51 (Wide.budget stock) (addressProxy stock) = true := by decide +kernel
  exact (scale_draw (rowDist rows) (fun w : Point => jointEvent s t R w.2 a b reuse w.1) (fun w => tailEvent s t R w.2 a b reuse
    (Wide.budget stock) w.1) (show (0:ℝ) ≤ 1/2^18 by norm_num)
    (fun x => weighted s t R x a b reuse)).trans
      ((mul_le_mul_of_nonneg_left (ks_bound s t R a b reuse rows hok) (by norm_num)).trans (by norm_num))
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
