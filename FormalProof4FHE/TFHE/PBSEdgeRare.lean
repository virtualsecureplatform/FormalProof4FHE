module
public import FormalProof4FHE.TFHE.PBSEdgeTrace
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Edge
open Triple.Dormant Double Fiber
set_option exponentiation.threshold 18000
open Coincide (either same twice opposite)
variable (s : Setup stock) (t : Twiddles) (r : RowWords)
  (i j : Fin 2048) (v : Vector)

local notation "A" => (fun u => refTrial s t r u i)
local notation "B" => refTrial s t r v j

def residual (u : Vector) (R : RingTape) (W : SwitchMasks) :=
  let x := Double.result s t r u i R
  let y := Double.result s t r v j R
  same (withRing s R) r x y W ∧ ¬either x y ∧ ¬compatible v u

theorem split (u : Vector) (R : RingTape) :
    (𝔼 W, flag (residual s t r i j v u R W)) ≤
      flag (matchEvent (A u) B true R) * (1/2^6300) +
        flag (∃ k, Coincide.arrives (A u) B k R) + flag (Coincide.periodic B R) := by
  let x := (A u).state R stock.n
  let y := (B).state R stock.n
  by_cases h : ¬either (twice x) (twice y)
  · obtain ⟨hp,ho|he⟩ := Coincide.cases_of_no_single _ _ h
    · have hh : matchEvent (A u) B true R := ⟨0,hp⟩
      rw [flag_true hh,one_mul]
      refine le_trans ?_ ((Coincide.opposite_bound (withRing s R) r _ _ ho).trans
        ((le_add_of_nonneg_right (flag_nonneg _)).trans (le_add_of_nonneg_right (flag_nonneg _))))
      exact Finset.expect_le_expect fun _ _ => monoFlag fun a => a.1
    rw [add_assoc]
    refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg (flag_nonneg _) (by positivity)))
    refine Finset.expect_le Finset.univ_nonempty fun W _ => ?_
    apply flag_union
    intro ha
    apply or_iff_not_imp_left.mpr
    intro hn
    by_contra hh
    have hb := Coincide.full (withRing s R) r W x y he ha.1
    exact ha.2.2 (two s t r i j v u R
      (Coincide.backwards _ _ (common_ref _ _ _ _ _ _ _) R hn _ le_rfl hb) hh)
  have hw (W : SwitchMasks) : ¬residual s t r i j v u R W := fun a => h a.2.1
  simp only [flag_false (hw _),Fintype.expect_const]
  exact add_nonneg (add_nonneg (mul_nonneg (flag_nonneg _) (by positivity)) (flag_nonneg _))
    (flag_nonneg _)

theorem rare :
    (𝔼 u, 𝔼 R, 𝔼 W, flag (residual s t r i j v u R W)) ≤ 1/2^7267 := by
  refine (Finset.expect_le_expect fun u _ => Finset.expect_le_expect fun R _ =>
    split s t r i j v u R).trans ?_
  simp only [Finset.expect_add_distrib,Fintype.expect_const,← Finset.expect_mul]
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_right
    (Fiber.common_bound s t r i j v true) (by positivity))
    (Finset.expect_le Finset.univ_nonempty fun u _ => Coincide.arrives_bound (A u) B))
    (Coincide.periodic_bound B)).trans ?_
  norm_num
end Circuit.Edge
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
