module
public import FormalProof4FHE.HasteBoots.HayateRole

@[expose] public section
/-!
# Sizes of the two no-PoW verifier programs

The row count is the number of physical rows, not the number of
opening occurrences. The gate coordinate count includes padding.
The accounting is for batches with more than one gate. A singleton
has no random shared-key fold. Seed and finish hashes, authentication,
and deterministic transcript frames are outside these two programs.
-/
namespace FormalProof4FHE.HasteBoots.HayateSchedule

open HayateStage (mainBill keyBill)
open HayateRole (calls)
open HayateVerifier (Format)
open scoped Classical
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 1024

abbrev mainEarly := HayateProducts.calls 17
abbrev fusedLate (k : ℕ) :=
  HayateCollect.calls (List.replicate 18 false ++ List.replicate 19 false) k
abbrev prefixLate (e : ℕ) := List.replicate (17+e+2) false ++ List.replicate 8 false
abbrev keyEarly (k : ℕ) :=
  HayateCollect.calls (List.replicate 8 false) k ++ HayateProducts.calls 7
abbrev keyLate (k : ℕ) := HayateCollect.calls (List.replicate 9 false) k

def fused (k e r : ℕ) := calls 17 (20+e) 18 (mainBill r) mainEarly (fusedLate k)
def prefixed (e r : ℕ) := calls 17 (20+e) 18 (mainBill r) mainEarly (prefixLate e)
def switching (k e : ℕ) := calls 12 (10+e) 11 keyBill (keyEarly k) (keyLate k)

def mainGkr (e : ℕ) := (HayateGkr.calls 17 (20+e)).length
def keyGkr (e : ℕ) := (HayateGkr.calls 12 (10+e)).length

theorem counts (k e r : ℕ) :
    (fused k e r).length = 115 + mainGkr e + k*37 + (r+46) ∧
    (prefixed e r).length = 115 + mainGkr e + (27+e) + (r+46) ∧
    (switching k e).length = k*8 + 55 + keyGkr e + k*9 + 26 ∧
    (fused k e r).count true = 6 ∧ (prefixed e r).count true = 6 ∧
    (switching k e).count true = 6 := by
  obtain ⟨a,b,c,d⟩ := HayateStage.counts r
  obtain ⟨l,m⟩ := HayateProducts.count 17
  obtain ⟨o,p⟩ := HayateProducts.count 7
  have f := HayateCollect.counts (List.replicate 18 false ++ List.replicate 19 false) k
  have v := HayateCollect.counts (List.replicate 8 false) k
  have w := HayateCollect.counts (List.replicate 9 false) k
  simp only [fused,prefixed,switching,calls,mainGkr,keyGkr,mainEarly,fusedLate,prefixLate,
    keyEarly,keyLate,List.length_append,List.count_append,a,b,c,d,l,m,o,p,f.1,f.2,v.1,v.2,
    w.1,w.2,(HayateGkr.count 17 (20+e)).2,(HayateGkr.count 12 (10+e)).2,
    List.length_replicate,List.count_replicate]
  simp
  omega

/-- Add four child seeds and four child finishes to compare with the
    audit of effective verifier requests, before any reciprocal retry.
    Four zero-length type declarations do not draw random coefficients. -/
theorem observed :
    (prefixed 1 216).length + (switching 2 1).length + 8 = 953 ∧
    (fused 2 1 228).length + (switching 2 1).length + 8 = 1011 ∧
    (prefixed 2 276).length + (switching 3 2).length + 8 = 1069 ∧
    (fused 3 2 294).length + (switching 3 2).length + 8 = 1169 := by
  have a := counts 2 1 216
  have b := counts 2 1 228
  have c := counts 3 2 276
  rw [a.2.1,a.2.2.1,b.1,c.2.1,c.2.2.1,(counts 3 2 294).1]
  unfold mainGkr keyGkr
  have m := (HayateGkr.count 17 (20+1)).1
  have n := (HayateGkr.count 12 (10+1)).1
  have l := (HayateGkr.count 17 (20+2)).1
  have s := (HayateGkr.count 12 (10+2)).1
  omega

theorem cost (bs : List Bool) (size : bs.length ≤ 2^18) (heavy : bs.count true = 6) :
    Format.Cost bs 133 := by
  rw [Format.cost,heavy]
  have h : (bs.length : ℝ) ≤ 2^18 := by exact_mod_cast size
  exact (add_le_add (mul_le_mul_of_nonneg_right h (by positivity)) le_rfl).trans (by norm_num)

theorem price {k e r : ℕ} (gates : k ≤ 1024) (bits : e ≤ 10)
    (rows : r ≤ 138*1024+192) :
    Format.Cost (fused k e r) 133 ∧ Format.Cost (prefixed e r) 133 ∧
    Format.Cost (switching k e) 133 := by
  obtain ⟨a,b,c,d,f,h⟩ := counts k e r
  have m : mainGkr e ≤ 562 := HayateGkr.small (by decide) (by omega)
  have l : keyGkr e ≤ 562 := HayateGkr.small (by decide) (by omega)
  exact ⟨cost _ (by omega) d,cost _ (by omega) f,cost _ (by omega) h⟩

end
end FormalProof4FHE.HasteBoots.HayateSchedule
