module
public import FormalProof4FHE.TFHE.PBSFringeStep
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Fringe
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
/-- Integer upper bounds in units of 1/512 of a group's base fee.
The index is the slack remaining after removing this group. -/
def tariff (n : ℕ) : ℕ :=
  if n ≤ 2 then 768 else
  if n ≤ 4 then 512 else
  if n ≤ 7 then 320 else
  if n ≤ 13 then 211 else
  if n ≤ 25 then 143 else
  if n ≤ 36 then 98 else
  if n ≤ 54 then 73 else
  if n ≤ 82 then 54 else
  if n ≤ 128 then 41 else
  if n ≤ 196 then 32 else
  if n ≤ 256 then 25 else
  if n ≤ 342 then 20 else
  if n ≤ 456 then 16 else
  if n ≤ 586 then 13 else
  if n ≤ 820 then 11 else
  if n ≤ 1024 then 9 else
  if n ≤ 1366 then 8 else
  if n ≤ 1639 then 7 else
  if n ≤ 2048 then 6 else 5

theorem tier (a t : ℕ) (f : ℕ → ℕ) (ha : f (t+1) ≤ a) (hf : Antitone f) :
    Antitone (fun n => if n ≤ t then a else f n) := by
  intro m n h
  dsimp only
  by_cases hm : m ≤ t
  · rw [ite_eq_left hm]
    split
    · exact le_rfl
    exact (hf (show t+1 ≤ n by omega)).trans ha
  rw [ite_eq_right hm, ite_eq_right (show ¬n ≤ t by omega)]
  exact hf h

theorem declining : Antitone tariff := by
  unfold tariff
  repeat' first | refine tier _ _ _ (by decide) ?_
  exact fun _ _ _ => le_rfl

set_option maxHeartbeats 600000 in
/-- Choose how much of the available exponent to spend on the
exceptional-neighbor cutoff and how much on the common target. -/
theorem choose_digit {n : ℕ} (hn : 2 ≤ n) :
    ∃ j : ℕ, j ≤ 4 ∧
      512*(n-1) + 1024*2^(3*j) ≤ tariff n * 2^(1+2*j) * (n-1) := by
  unfold tariff
  by_cases h0 : n ≤ 2
  · rw [ite_eq_left h0]
    refine ⟨0, by decide, ?_⟩
    norm_num
    omega
  rw [ite_eq_right h0]
  by_cases h1 : n ≤ 4
  · rw [ite_eq_left h1]
    refine ⟨0, by decide, ?_⟩
    norm_num
    omega
  rw [ite_eq_right h1]
  by_cases h2 : n ≤ 7
  · rw [ite_eq_left h2]
    refine ⟨1, by decide, ?_⟩
    norm_num
    omega
  rw [ite_eq_right h2]
  by_cases h3 : n ≤ 13
  · rw [ite_eq_left h3]
    refine ⟨1, by decide, ?_⟩
    norm_num
    omega
  rw [ite_eq_right h3]
  by_cases h4 : n ≤ 25
  · rw [ite_eq_left h4]
    refine ⟨1, by decide, ?_⟩
    norm_num
    omega
  rw [ite_eq_right h4]
  by_cases h5 : n ≤ 36
  · rw [ite_eq_left h5]
    refine ⟨2, by decide, ?_⟩
    norm_num
    omega
  rw [ite_eq_right h5]
  by_cases h6 : n ≤ 54
  · rw [ite_eq_left h6]
    refine ⟨2, by decide, ?_⟩
    norm_num
    omega
  rw [ite_eq_right h6]
  by_cases h7 : n ≤ 82
  · rw [ite_eq_left h7]
    refine ⟨2, by decide, ?_⟩
    norm_num
    omega
  rw [ite_eq_right h7]
  by_cases h8 : n ≤ 128
  · rw [ite_eq_left h8]
    refine ⟨2, by decide, ?_⟩
    norm_num
    omega
  rw [ite_eq_right h8]
  by_cases h9 : n ≤ 196
  · rw [ite_eq_left h9]
    refine ⟨2, by decide, ?_⟩
    norm_num
    omega
  rw [ite_eq_right h9]
  by_cases h10 : n ≤ 256
  · rw [ite_eq_left h10]
    refine ⟨3, by decide, ?_⟩
    norm_num
    omega
  rw [ite_eq_right h10]
  by_cases h11 : n ≤ 342
  · rw [ite_eq_left h11]
    refine ⟨3, by decide, ?_⟩
    norm_num
    omega
  rw [ite_eq_right h11]
  by_cases h12 : n ≤ 456
  · rw [ite_eq_left h12]
    refine ⟨3, by decide, ?_⟩
    norm_num
    omega
  rw [ite_eq_right h12]
  by_cases h13 : n ≤ 586
  · rw [ite_eq_left h13]
    refine ⟨3, by decide, ?_⟩
    norm_num
    omega
  rw [ite_eq_right h13]
  by_cases h14 : n ≤ 820
  · rw [ite_eq_left h14]
    refine ⟨3, by decide, ?_⟩
    norm_num
    omega
  rw [ite_eq_right h14]
  by_cases h15 : n ≤ 1024
  · rw [ite_eq_left h15]
    refine ⟨3, by decide, ?_⟩
    norm_num
    omega
  rw [ite_eq_right h15]
  by_cases h16 : n ≤ 1366
  · rw [ite_eq_left h16]
    refine ⟨3, by decide, ?_⟩
    norm_num
    omega
  rw [ite_eq_right h16]
  by_cases h17 : n ≤ 1639
  · rw [ite_eq_left h17]
    refine ⟨3, by decide, ?_⟩
    norm_num
    omega
  rw [ite_eq_right h17]
  by_cases h18 : n ≤ 2048
  · rw [ite_eq_left h18]
    refine ⟨4, by decide, ?_⟩
    norm_num
    omega
  rw [ite_eq_right h18]
  refine ⟨4, by decide, ?_⟩
  norm_num
  omega
end Circuit.Fringe
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
