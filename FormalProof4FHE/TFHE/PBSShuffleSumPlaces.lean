module
public import FormalProof4FHE.TFHE.PBSShuffleSumProduct
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.ShuffleSum
open Double Triple.Dormant Transcript
open scoped Classical
open Pivot (Site)
open Letters (places letter)
open PhaseSum (parallel)
open Five (Oct)
set_option exponentiation.threshold 18000

variable (k : Response.Fixed) (t : Twiddles)
local notation "S" => Logged.setup k
local notation "E" => Logged.errors k
local notation "σ" => secret (Prod.fst k)
local notation "R" => Prod.fst (Prod.snd k)
local notation "T" => Prod.snd (Prod.snd k)

open Harmonic (Tuple requests)
open Sparse (issued)
variable (f : Hybrid.Registers)
variable {n : ℕ} (cs : Fin n → Cipher) (q : Tuple n)

local notation "op" => ((0,0) : Op)
local notation "X" => Hybrid.query f op
variable (bs : List Op)

set_option maxRecDepth 8192

local notation "OK" => Greedy.cool σ t T R

variable {r M : ℕ} (W : Fin r → Z)

def enough := ∀ a ∈ List.ofFn W, 2 * (List.ofFn W).count a + 1 ≤ (places q a).card

theorem number (a : Z) : (places q a).card = (List.ofFn q).count a := by
  induction n with
  | zero => simp [places]
  | succ n ih =>
    have hc : (places q a).card = (if q 0 = a then 1 else 0) +
        (places (Fin.tail q) a).card := by
      unfold places
      rw [Finset.card_filter,Finset.card_filter,Fin.sum_univ_succ]
      rfl
    rw [hc,ih (Fin.tail q),List.ofFn_succ,List.count_cons,add_comm]
    simp
    rfl

theorem twice (q : Tuple (n+1)) (h : enough q W) :
    (List.ofFn W ++ List.ofFn W).Subperm (List.ofFn (Fin.tail q)) := by
  refine List.subperm_iff_count.mpr fun a => ?_
  rw [List.count_append]
  by_cases ha : a ∈ List.ofFn W
  · have hc := h a ha
    rw [number,List.ofFn_succ,List.count_cons] at hc
    change _ ≤ (List.ofFn fun j => q j.succ).count a
    split at hc <;> omega
  simp [List.count_eq_zero_of_not_mem ha]

theorem tracks (q : Tuple (n+1)) : Letters.weights q =
    increments Letters.encode (fun a => parallel (ι:=Site) (letter a)) (List.ofFn (Fin.tail q)) := by
  rw [increments,List.map_ofFn]
  rfl
end Circuit.ShuffleSum
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
