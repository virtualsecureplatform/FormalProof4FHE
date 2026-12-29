module
public import FormalProof4FHE.HasteBoots.HayateStageOrder

@[expose] public section
/-!
# Query counts for the ordered openings

The longest request bounds the exponent of the within-row mixer.
Neither the number of gates nor coalescing direct lookup tables
changes the maximum for rotation.
-/
namespace FormalProof4FHE.HasteBoots.HayateStageQueries

open HayateLocations (Version)
open HayateStageOrder
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000

def peak (l : List Request) := (l.map Request.queries).foldr max 0

def rounds : Version → ℕ → ℕ
  | .fused, k => 3+5*k
  | .prefixed, _ => 7

def queries : Version → ℕ
  | .fused => 14
  | .prefixed => 10

theorem peak_le (l : List Request) (n : ℕ) :
    peak l ≤ n ↔ ∀ s ∈ l, s.queries ≤ n := by
  induction l with
  | nil => simp [peak]
  | cons a l ih =>
    change max a.queries (peak l) ≤ _ ↔ _
    rw [max_le_iff,ih]
    simp

theorem le_peak (l : List Request) (s : Request) (h : s ∈ l) : s.queries ≤ peak l :=
  (peak_le _ _).mp le_rfl s h

theorem shared_le (k : ℕ) : shared k ≤ 6 := by
  unfold shared
  split <;> decide

theorem rotation_queries (v : Version) {k : ℕ} (pos : 0 < k) (same : Same) :
    peak (rotation v k same) = queries v := by
  have sm := shared_le k
  apply Nat.le_antisymm
  · rw [peak_le]
    intro s hs
    cases v
    · simp [rotation,rest,across,fusedGate] at hs
      rcases hs with rfl | rfl | rfl | ⟨g,_,rfl|rfl|rfl|rfl|rfl⟩ <;>
        simp only [queries] <;> omega
    simp [rotation,rest] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [queries] <;> omega
  cases v
  · refine le_peak _ ⟨[20*0+17],14,false⟩ ?_
    simp only [rotation,rest,List.mem_cons,across]
    refine Or.inr (Or.inr (Or.inr (List.mem_flatMap.mpr ⟨0,List.mem_range.mpr pos,?_⟩)))
    exact List.mem_cons_self
  exact le_peak _ ⟨grouped k 19 16 1,10,true⟩ (by simp [rotation,rest])

theorem switching_queries (v : Version) (k : ℕ) (same : Same) :
    peak (switching v k same) = shared k := by
  apply Nat.le_antisymm
  · rw [peak_le]
    have small : 1 ≤ shared k := by unfold shared; split <;> decide
    intro s hs
    simp [switching,across] at hs
    rcases hs with ⟨g,_,rfl⟩ | rfl | rfl | rfl | ⟨g,_,rfl⟩ <;> first | exact small | exact le_rfl
  exact le_peak _ ⟨grouped k 26 0 14,shared k,true⟩ (by simp [switching])

theorem count {k d : ℕ} (f : ℕ → List Request) (each : ∀ g, (f g).length = d) :
    (across k f).length = k*d := by
  unfold across
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,List.length_append,ih,
      each,Nat.succ_mul]

theorem rotation_stages (v : Version) (k : ℕ) (same : Same) :
    (rotation v k same).length = rounds v k := by
  cases v
  · simp only [rotation,rest,List.length_cons,rounds,count fusedGate (d := 5) (fun _ => rfl)]
    omega
  rfl

theorem switching_stages (v : Version) (k : ℕ) (same : Same) :
    (switching v k same).length = 2*k+3 := by
  unfold switching
  rw [List.length_append,List.length_append,count (d := 1) _ (fun _ => rfl),
    count (d := 1) _ (fun _ => rfl)]
  simp only [List.length_cons,List.length_nil]
  omega

end FormalProof4FHE.HasteBoots.HayateStageQueries
