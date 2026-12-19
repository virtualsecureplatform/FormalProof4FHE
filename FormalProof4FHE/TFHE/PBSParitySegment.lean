module
public import FormalProof4FHE.TFHE.PBSParitySum
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Parity
open Triple.Dormant Double Fiber
open Hybrid (Registers Bits)
variable (t : Twiddles) (d : ℕ) {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock)
variable (os : List Op) (o : Op) (tail : List Op)

theorem reserve_mono : Monotone reserve :=
  fun _ _ h => mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (Folded.price_mono h) (by norm_num)) (by norm_num)

theorem all (h : Fiber.linked os) (hn : os.length ≤ 5516) :
    |Hybrid.shared t d bits rows os| ≤ reserve os.length := by
  simpa only [Hybrid.shared,List.length_reverse] using
    segment t d bits rows [] os.reverse (by rwa [List.reverse_reverse]) (by rwa [List.length_reverse])

def before (bs prior later : List Op) :=
  Hybrid.accumulate (fun ps a ts => Hybrid.response t d bits rows ps a (later ++ ts)) bs prior

theorem append (bs ps ys : List Op) :
    Hybrid.accumulate (Hybrid.response t d bits rows) (bs ++ ys) ps =
      before t d bits rows bs ps ys.reverse +
      Hybrid.accumulate (Hybrid.response t d bits rows) ys (bs.reverse ++ ps) := by
  induction bs generalizing ps with
  | nil => simp [before,Hybrid.accumulate]
  | cons a bs ih =>
    rw [List.cons_append,Hybrid.accumulate,ih,List.reverse_append,List.reverse_cons,
      List.append_assoc,List.singleton_append,before,before,Hybrid.accumulate,add_assoc]

def early (xs ys : List Op) := before t d bits rows xs.reverse [] ys

theorem trim_bound (xs ys : List Op) (h : Fiber.linked ys) (hn : ys.length ≤ 5516) :
    |Hybrid.shared t d bits rows (ys ++ xs) - early t d bits rows xs ys| ≤ reserve ys.length := by
  rw [Hybrid.shared,List.reverse_append,append,List.reverse_reverse,List.reverse_reverse,
    List.append_nil,early,add_sub_cancel_left]
  simpa only [List.length_reverse] using
    segment t d bits rows xs ys.reverse (by rwa [List.reverse_reverse]) (by rwa [List.length_reverse])
end Circuit.Parity
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
