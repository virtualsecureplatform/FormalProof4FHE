module
public import FormalProof4FHE.TFHE.PBSHybridOffset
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

theorem move (a : Merge.Key) (m : Inputs (n+1))
    (j : Fin (n+1)) (b : ℕ) (hb : slope os o.1 j b + slope os o.2 j b = 262144)
    (u : Offset) (i : Suffix) :
    Layer.rearWord (ask t bits os o z y a (m.1 + bump j b u,m.2)) i ≡
      Layer.rearWord (ask t bits os o z y a m) i - 262144 * (u i).val [ZMOD 2^32] := by
  refine (Layer.entry_nand _ _ _).trans (((offset t bits os o.1 z a m j b u i).neg.sub
    (offset t bits os o.2 (second o z y) a m j b u i)).trans ?_)
  refine Int.ModEq.trans ?_ ((Layer.entry_nand _ _ _).sub_right _).symm
  apply congrArg (fun x : ℤ => x % 2^32)
  linear_combination -((u i).val:ℤ)*hb

theorem recover (x c e : Cipher) (i : Suffix) (u v : Fin 16384) (hc : ¬active c) (he : ¬active e)
    (hu : Layer.rearWord c i ≡ Layer.rearWord x i - 262144 * u.val [ZMOD 2^32])
    (hv : Layer.rearWord e i ≡ Layer.rearWord x i - 262144 * v.val [ZMOD 2^32]) :
    u = v := by
  have h₁ := inactive_range c hc i
  have h₂ := inactive_range e he i
  have h₃ := (c (some (rear i))).isLt
  have h₄ := (e (some (rear i))).isLt
  have hw := hu.sub hv
  norm_num [Int.ModEq,Layer.rearWord] at hw
  apply Fin.ext
  omega
end Circuit.Hybrid
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
