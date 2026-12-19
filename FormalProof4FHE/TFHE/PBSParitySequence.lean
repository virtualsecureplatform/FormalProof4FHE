module
public import FormalProof4FHE.TFHE.PBSParityRisk
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Parity
open Triple.Dormant Double Fiber
open Folded (price positive risk)
variable (s : Setup stock) (t : Twiddles) (r : RowWords) (f : RingTape → Hybrid.Registers)

theorem sequence (a : Op) (tail : List Op)
    (hl : Fiber.linked (tail ++ [a])) (hn : tail.length ≤ 5516) :
    (𝔼 R, 𝔼 W, flag (disrupted s t (R,W,r) (f R) a tail)) ≤ charge tail.length := by
  induction tail with
  | nil =>
    refine Finset.expect_le Finset.univ_nonempty fun R _ => ?_
    refine Finset.expect_le Finset.univ_nonempty fun W _ => ?_
    have he : ¬disrupted s t (R,W,r) (f R) a [] := fun h =>
      h.2 ⟨available _ h.1,trivial⟩
    exact (flag_false he).le.trans (charge_nonneg _)
  | cons o os ih =>
    rw [List.cons_append,Fiber.linked] at hl
    rw [List.length_cons] at hn ⊢
    obtain ⟨p,ps,he⟩ : ∃ p ps, os ++ [a] = p::ps := by
      cases os with
      | nil => exact ⟨a,[],rfl⟩
      | cons p ps => exact ⟨p,ps ++ [a],rfl⟩
    have hh := hl.1.resolve_left (by simp)
    have hc : ps.length = os.length := by
      have ht := congrArg List.length he
      simp only [List.length_append,List.length_cons,List.length_nil] at ht
      omega
    refine (Finset.expect_le_expect fun R _ => Finset.expect_le_expect fun W _ =>
      flag_union (fun hx => extend s t (R,W,r) (f R) a o p os hx ps he)).trans ?_
    simp only [Finset.expect_add_distrib]
    refine (add_le_add (ih hl.2 (by omega)) (adaptive s t r f ps p o hh)).trans_eq ?_
    rw [hc,step hn]
end Circuit.Parity
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
