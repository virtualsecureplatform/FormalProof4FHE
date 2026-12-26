module
public import FormalProof4FHE.TFHE.PBSLettersTrack
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Letters
open Double Triple.Dormant Transcript
open scoped Classical
open Pivot (Site)
open PhaseSum (fibres displacement preimage)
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

def places (a : Z) := Finset.univ.filter fun i => q i = a

def repeated := ∃ a, ¬Quarter.low a ∧ 9 ≤ (places q a).card

theorem number (a : Z) :
    (places q a).card ≤ (List.ofFn fun i => row (q i)).count (row a) := by
  induction n with
  | zero => simp [places]
  | succ n ih =>
    have hc : (places q a).card = (if q 0 = a then 1 else 0) +
        (places (Fin.tail q) a).card := by
      unfold places
      rw [Finset.card_filter,Finset.card_filter,Fin.sum_univ_succ]
      rfl
    rw [hc,List.ofFn_succ,List.count_cons,add_comm]
    refine Nat.add_le_add (ih (Fin.tail q)) ?_
    by_cases h : q 0 = a <;> simp [h]

theorem enough (q : Tuple (n+1)) (h : repeated q) :
    ∃ a, ¬Quarter.low a ∧ 8 ≤ (weights q).count (row a) := by
  obtain ⟨a,ha,hh⟩ := h
  have hc := hh.trans (number q a)
  rw [List.ofFn_succ,List.count_cons] at hc
  refine ⟨a,ha,?_⟩
  unfold weights
  split at hc <;> omega
end Circuit.Letters
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
