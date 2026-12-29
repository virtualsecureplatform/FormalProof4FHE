module
public import FormalProof4FHE.HasteBoots.HayateCoins
public import FormalProof4FHE.HasteBoots.HayateRegistry

@[expose] public section
/-!
# One vector request for six shared-key folds

The six powers are tested against the whole list of possible committed
sources at once. The residual can contain any number of coefficient
equalities. For each candidate a single nonzero equality bounds the
probability that all checks pass. A batch of one needs no challenge.
-/
namespace FormalProof4FHE.HasteBoots.HayateShared

open HayateCandidates.Book (unionRisk)
open HayateCubic (Pool)
open HayateCoins (Fold Vector drawVec vector)
open HayateScript HayateChecks
open HayateTape (fraction)
open NativeFields (Goldilocks)
open WhirAuxLinear (poly combine)
open Finset
open scoped Classical
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 1024

variable {A I Y : Type} {log : Log} {g : ℕ}

theorem union_fraction [Fintype Y] (s : Finset I) (b : I → Y → Prop)
    (e : ℝ) (h : ∀ i ∈ s, fraction (b i) ≤ e) :
    fraction (unionRisk s b) ≤ s.card * e := by
  have sub : univ.filter (unionRisk s b) ⊆ s.biUnion (fun i => univ.filter (b i)) := by
    intro y hy
    obtain ⟨i,hi,q⟩ := (mem_filter.mp hy).2
    exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_univ _,q⟩⟩
  have c := (card_le_card sub).trans card_biUnion_le
  have lim := sum_le_sum h
  rw [sum_const,nsmul_eq_mul] at lim
  refine le_trans ?_ lim
  simp only [fraction,HayateFiatShamir.rate,← sum_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast c) (by positivity)

structure Family (I A : Type) (g : ℕ) where
  bound : g+1 ≤ 1024
  residual : I → A → Fin (g+1) → Goldilocks

namespace Family

variable (p : Pool I) (s : Family I A g)

def fold (i : I) : Fold (g+1) A :=
  ⟨by omega,s.bound,fun a => poly (s.residual i a),fun _ => WhirAuxLinear.degree _⟩

def valid (i : I) := ∀ a l, s.residual i a l = 0
def equations (i : I) (v : Vector 6) := ∀ a j, combine (s.residual i a) (v j) = 0

theorem fold_valid {i : I} (h : (s.fold i).valid) : s.valid i := by
  intro a l
  have eq : poly (s.residual i a) = 0 := h a
  rw [← WhirAuxLinear.coeff (s.residual i a) l,eq,Polynomial.coeff_zero]

theorem fold_eqs {i : I} {v : Vector 6} (h : s.equations i v) :
    (s.fold i).equations v := by
  intro a j
  rw [← Fin.sum_univ_eq_sum_range]
  refine Eq.trans ?_ (h a j)
  apply sum_congr rfl
  intro l _
  simp only [fold,WhirAuxLinear.coeff]
  exact mul_comm _ _

def bad := unionRisk p.list (fun i => (s.fold i).bad)

theorem price : fraction (drawVec (bad p s)) ≤ 1/(2:ℝ)^288 := by
  have h := union_fraction p.list (fun i => (s.fold i).bad) _
    (fun _ _ => HayateCoins.Fold.rate_le _)
  have cap : (p.list.card : ℝ) ≤ 2^35 := by exact_mod_cast p.bound
  refine (HayateCoins.cost (by decide) (bad p s)).trans
    ((add_le_add le_rfl (h.trans (mul_le_mul_of_nonneg_right cap (by positivity)))).trans ?_)
  norm_num

def test : Test := ⟨drawVec (bad p s),(price p s).trans (by norm_num)⟩

def play : Script (Vector 6) [true] := (Script.wide (test p s)).map (vector 6)

theorem recover {v : Vector 6} (safe : Safe log) (run : Runs log (play p s) v)
    {i : I} (hi : i ∈ p.list) (ok : s.equations i v) : s.valid i := by
  obtain ⟨raw,hr,rfl⟩ := run.map
  apply s.fold_valid
  by_contra ne
  exact HayateCoins.avoid safe (bad := bad p s) hr.wide ⟨i,hi,ne,s.fold_eqs ok⟩

theorem singleton (a : Family I A 0) (i : I)
    (ok : ∀ j, a.residual i j 0 = 0) : a.valid i := by
  intro j l
  rw [show l = 0 by apply Fin.ext; simp]
  exact ok j

end Family

/-- Multiplication by the shared key is linear in the gate input.
    This identity is also used with one term in the switching role. -/
theorem folded_product {t : ℕ} (v : Goldilocks) (key : Fin t → Goldilocks)
    (a : Fin t → Fin g → Goldilocks) (b : Fin g → Goldilocks) :
    combine (fun l => (∑ i, a i l * key i) - b l) v =
      (∑ i, combine (a i) v * key i) - combine b v := by
  simp only [combine,mul_sub,mul_sum,sum_sub_distrib,sum_mul,mul_assoc]
  rw [sum_comm]

end
end FormalProof4FHE.HasteBoots.HayateShared
