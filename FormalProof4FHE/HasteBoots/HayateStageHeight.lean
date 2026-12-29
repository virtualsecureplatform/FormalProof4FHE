module
public import FormalProof4FHE.HasteBoots.HayateStageCost
public import FormalProof4FHE.HasteBoots.HayateGeometry

@[expose] public section
/-!
# Physical rows charged to an opening request
-/
namespace FormalProof4FHE.HasteBoots.HayateStageHeight

open HayateLocations (Version)
open HayateStageOrder
open HayateStageCost
open HayateGeometry (height duplicated stride)
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

variable {v : Version} {k g : ℕ}

theorem digits (hg : g < k) {a b : ℕ} (fit : a+b ≤ 16) :
    cost (height v k) (block (width v*g+a) b) = b*3 := by
  apply consecutive
  intro i hi
  cases v <;> simp only [width,height,duplicated,stride] <;> split_ifs <;> omega

theorem product (hg : g < k) : height v k (width v*g+16) = 6 := by
  cases v <;> simp only [width,height,duplicated,stride] <;> split_ifs <;> omega

theorem state (hg : g < k) : height .fused k (20*g+17) = 6 := by
  simp only [height,duplicated,stride]
  split_ifs <;> omega

theorem borrows (hg : g < k) : cost (height v k)
    (block (width v*g + if direct v k then 34 else width v-2) 2) = 6 := by
  change _ = 2*3
  apply consecutive
  intro i hi
  cases v <;> simp [width,height,duplicated,stride,direct]
  repeat' first | omega | split

theorem keys (v : Version) (k : ℕ) :
    cost (height v k) (block (if direct v k then 18 else width v*k) 16) = 96 := by
  change _ = 16*6
  apply consecutive
  intro i hi
  cases v <;> simp [width,height,duplicated,stride,direct]
  repeat' first | omega | split

theorem lookup (v : Version) (k : ℕ) : cost (height v k) (parts v k) = k*54 := by
  unfold parts sources
  apply perGate
  intro g hg
  rw [append,borrows hg]
  have hd := digits (v := v) hg (a := 0) (b := 16) (by decide)
  rw [Nat.add_zero] at hd
  rw [hd]

theorem mixed (v : Version) (k : ℕ) :
    cost (height v k) (grouped k (width v) 0 17) = k*54 := by
  unfold grouped
  apply perGate
  intro g hg
  have hd := digits (v := v) hg (a := 0) (b := 16) (by decide)
  change cost _ ((List.range (16+1)).map _) = _
  rw [List.range_succ,List.map_append,append,List.map_singleton,cons,nil]
  change cost (height v k) (block _ 16) + (height v k (width v*g+0+16)+0) = _
  rw [hd, Nat.add_zero, product hg]

end
end FormalProof4FHE.HasteBoots.HayateStageHeight
