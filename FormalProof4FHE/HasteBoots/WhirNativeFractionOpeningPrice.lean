module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionOpeningWeights

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionOpeningPrice

open Finset
noncomputable section

/-- Count calls to the quartic multiply-add in the four branches of add_short. -/
def short (n off i : ℕ) : ℕ :=
  if i < n then 1
  else if i < n+4 then 1
  else if off ≤ i then (if i < off+4 then 1 else 0)
  else 0

set_option maxHeartbeats 100000 in
theorem shortCount (n off k : ℕ) (sep : n+4 ≤ off) (hi : off+4 ≤ k) :
    ∑ i ∈ range k, short n off i = n+8 := by
  have eq (i : ℕ) : short n off i = (if i < n+4 then 1 else 0) +
      (if off ≤ i ∧ i < off+4 then 1 else 0) := by
    unfold short
    split_ifs <;> omega
  have before : {i ∈ range k | i < n+4} = range (n+4) := by
    ext i
    simp only [mem_filter,mem_range]
    omega
  have after : {i ∈ range k | off ≤ i ∧ i < off+4} = Ico off (off+4) := by
    ext i
    simp only [mem_filter,mem_range,mem_Ico]
    omega
  simp only [eq,sum_add_distrib,sum_boole,before,after,card_range,Nat.card_Ico,Nat.cast_id]
  omega

def entry (i : ℕ) := 1 + short 1534 32268 i + short 255 32272 i + 1

theorem total (k : ℕ) (cap : 32276 ≤ k) :
    2 + ∑ i ∈ range k, entry i = 2 + k + (1534+8) + (255+8) + k := by
  simp only [entry,sum_add_distrib,shortCount 1534 32268 k (by decide) (by omega),
    shortCount 255 32272 k (by decide) cap,sum_const,card_range,smul_eq_mul]
  omega

/-- Includes the two products forming beta squared and cubed before the scan. -/
theorem products : 2 + ∑ i ∈ range 32768, entry i = 67343 :=
  total 32768 (by decide)

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionOpeningPrice
