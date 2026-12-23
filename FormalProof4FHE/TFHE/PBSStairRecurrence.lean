module
public import FormalProof4FHE.TFHE.PBSStairRows
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Stair
open Triple.Dormant Nibble
/-- The cumulative response after j coordinates. -/
def acc (a : ℕ → Z) : ℕ → Z
  | 0 => 0
  | j+1 => 2 * acc a j + a j

def directionOf (a : ℕ → Z) : Direction := fun i _ _ => acc a i.val + a i.val

theorem prescribed (a : ℕ → Z) {j : ℕ} (hj : j ≤ switched stock) :
    partialSum (directionOf a) j = acc a j := by
  induction j with
  | zero => exact start _
  | succ j ih =>
    have h := more (directionOf a) ⟨j,hj⟩
    change partialSum _ (j+1) = partialSum _ j + (acc a j + a j) at h
    rw [h,ih (Nat.le_of_succ_le hj),acc,two_mul,add_assoc]

def realizes (L : HistoryLog) (n : ℕ) :=
  ∀ (i : Suffix), i.val < n → ∀ d,
    coeff (L i.val) d = cell d i - partialSum d i.val

def finalRow (c : Cipher) (n : ℕ) := ∀ d, coeff c d = partialSum d n

variable {L : HistoryLog} {n : ℕ} (h : realizes L n)

include h

theorem triangular (a : ℕ → Z) (hn : n ≤ switched stock) (j : ℕ) (hj : j < n) :
    coeff (L j) (directionOf a) = a j := by
  have hh := h ⟨j,hj.trans_le hn⟩ hj (directionOf a)
  change coeff (L j) _ = acc a j + a j - partialSum _ j at hh
  rw [hh,prescribed a (hj.le.trans hn),add_sub_cancel_left]

theorem sum_eq (d : Direction) (hn : n ≤ switched stock) :
    partialSum d n = acc (fun j => coeff (L j) d) n := by
  induction n with
  | zero => exact start _
  | succ n ih =>
    let i : Suffix := ⟨n,hn⟩
    have he := h i (Nat.lt_succ_self _) d
    have hh := ih (fun j hj => h j (Nat.lt_succ_of_lt hj)) (Nat.le_of_succ_le hn)
    rw [acc,←hh,he,more d i]
    change partialSum d n + cell d i = 2 * partialSum d n + (cell d i - partialSum d n)
    ring

theorem no_shift {c : Cipher} (hc : finalRow c n) (hn : n ≤ switched stock) (d : Direction)
    (hs : Nibble.silent L n d) : coeff c d = 0 := by
  rw [hc,sum_eq h d hn]
  suffices ∀ j, j ≤ n → acc (fun j => coeff (L j) d) j = 0 from this n le_rfl
  intro j hj
  induction j with
  | zero => rfl
  | succ j ih => rw [acc,ih (Nat.le_of_succ_le hj),hs j hj,mul_zero,add_zero]
end Circuit.Stair
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
