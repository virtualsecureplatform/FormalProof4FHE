module
public import FormalProof4FHE.TFHE.PBSHybridMove
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Hybrid
open Triple.Dormant
open Merge (Frame)
open Response (attach)
open Shared.Circuit (push)
variable (t : Twiddles) (d : ℕ) (k : Response.Fixed)
variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock)
local notation "ν" => inputLaw rows (n+1)
local notation "μ" => Merge.keys rows

variable (os : List Op) (o : Op)
variable (z y : Frame)

set_option exponentiation.threshold 8192

theorem silent (a : Merge.Key) (e : Fin (n+1) → Word) (ho : ¬computed os o) :
    (𝔼 m : MasksIn (n+1), flag (¬active (ask t bits os o z y a (m,e)))) ≤ 1/2^5516 := by
  obtain ⟨j,b,hb⟩ := slopes os o n ho
  apply perm_bound _ (fun u => Equiv.addRight (bump j b u))
  intro m
  let P := fun u => ¬active (ask t bits os o z y a (m + bump j b u,e))
  refine (Five.unique_bound P ?_).trans ?_
  · intro u v hu hv
    funext i
    exact recover _ _ _ _ _ _ hu hv (move t bits os o z y a (m,e) j b hb u i)
      (move t bits os o z y a (m,e) j b hb v i)
  rw [Fintype.card_fun,Fintype.card_fin,show Fintype.card Suffix = 394 from Fintype.card_fin 394]
  rw [show (16384:ℕ)^394 = 2^5516 by decide +kernel]
  rw [Nat.cast_pow,Nat.cast_ofNat]

theorem inactive (ho : ¬computed os o) :
    ((μ).prod ν).real {w | ¬active (ask t bits os o z y w.1 w.2)} ≤ 1/2^5516 := by
  apply Gates.average _ _ (by positivity)
  intro a
  rw [inputLaw,Coupled.mean_left _ (fun m e => ¬active (ask t bits os o z y a (m,e)))]
  exact Coupled.avg_flag _ _ (by positivity) (fun e => silent t bits os o z y a e ho)
end Circuit.Hybrid
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
