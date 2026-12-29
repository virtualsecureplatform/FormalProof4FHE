module
public import FormalProof4FHE.HasteBoots.HayateStageHeight

@[expose] public section
/-!
# Exact sparse opening counts for arbitrary batch sizes

The lookup adjustment counts omitted *source tables*. A rotation
source takes three rows and a switching source takes one.
-/
namespace FormalProof4FHE.HasteBoots.HayateOpeningCosts

open HayateLocations (Version)
open HayateStageOrder
open HayateStageCost
open HayateGeometry (height)
open HayateStageHeight (digits product state keys lookup mixed)
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 19000

def omitted (solo : Bool) (same : Same) (l : List ℕ) :=
  l.length - (selected solo same l).length

def rate : Version → ℕ
  | .fused => 174
  | .prefixed => 168

variable {k g : ℕ}

theorem savings (solo : Bool) (same : Same) (l : List ℕ) (h : ℕ → ℕ) (d : ℕ)
    (each : ∀ i ∈ l, h i = d) :
    cost h (selected solo same l) + omitted solo same l*d = cost h l := by
  have le : (selected solo same l).length ≤ l.length := by
    unfold selected
    split
    · apply List.length_filter_le
    · exact le_rfl
  have few : ∀ i ∈ selected solo same l, h i = d :=
    fun i hi => each i ((retain _ _ _ _).mp hi).1
  rw [uniform _ _ few,uniform _ _ each,← Nat.add_mul,omitted,Nat.add_sub_of_le le]

theorem direct_source (i : ℕ) (mem : i ∈ parts .fused 1) :
    height .fused 1 i = 3 := by
  change i ∈ block 0 16 ++ block 34 2 at mem
  have h : i < 16 ∨ 34 ≤ i := by
    rcases List.mem_append.mp mem with h | h
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
      exact .inl (by simpa using List.mem_range.mp hj)
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
      exact .inr (by omega)
  simp [height,HayateGeometry.duplicated,h]

theorem charged (v : Version) (k : ℕ) (same : Same) :
    cost (height v k) (selected (direct v k) same (parts v k)) +
      omitted (direct v k) same (parts v k)*3 = k*54 := by
  rw [← lookup v k]
  cases v
  · by_cases eq : k = 1
    · subst k
      exact savings _ _ _ _ _ direct_source
    simp [direct,selected,omitted,eq]
  simp [direct,selected,omitted]

theorem gate (hg : g < k) : bill (height .fused k) (fusedGate g) = 66 := by
  have left := digits (v := .fused) hg (a := 0) (b := 8) (by decide)
  have right := digits (v := .fused) hg (a := 8) (b := 8) (by decide)
  have prod := product (v := .fused) hg
  simp only [width,Nat.add_zero] at left right prod
  simp only [bill,fusedGate,cons,charge,nil,state hg,prod,left,right]

theorem prefix_count (k : ℕ) : bill (height .prefixed k) (rest .prefixed k) = k*60 := by
  have sums : cost (height .prefixed k) (grouped k 19 16 1) = k*6 := by
    apply perGate
    intro g hg
    change cost _ [19*g+16] = _
    rw [cons,nil,Nat.add_zero]
    exact product hg
  have half (i : ℕ) (hi : i+8 ≤ 16) :
      cost (height .prefixed k) (grouped k 19 i 8) = k*24 :=
    perGate _ _ fun _ hg => digits hg hi
  simp only [bill,rest,cons,charge,nil,sums,half 0 (by decide),half 8 (by decide)]
  omega

theorem tail (v : Version) (k : ℕ) :
    bill (height v k) (rest v k) = k*(rate v-108) := by
  cases v
  · exact perGate _ _ fun _ hg => gate hg
  exact prefix_count k

theorem rotation_rows (v : Version) (k : ℕ) (same : Same) :
    bill (height v k) (rotation v k same) + omitted (direct v k) same (parts v k)*3 =
      rate v*k+96 := by
  have more := tail v k
  unfold bill at more ⊢
  simp only [rotation,cons,charge,mixed,keys,more]
  have net := charged v k same
  cases v <;> simp only [rate] at * <;> omega

theorem rotation_bound (v : Version) (k : ℕ) (same : Same) :
    bill (height v k) (rotation v k same) ≤ rate v*k+96 :=
  (Nat.le_add_right _ _).trans_eq (rotation_rows v k same)

theorem rotation_exact (v : Version) (k : ℕ) (same : Same)
    (ok : Distinct (direct v k) same (parts v k)) :
    bill (height v k) (rotation v k same) = rate v*k+96 := by
  simpa only [omitted,unchanged ok,Nat.sub_self,Nat.zero_mul,Nat.add_zero] using
    rotation_rows v k same

def single (_ : ℕ) : ℕ := 1

theorem unit (a n : ℕ) : cost single (block a n) = n := by
  simpa using consecutive single a n (d := 1) fun _ _ => rfl

theorem key_sources (v : Version) (k : ℕ) : cost single (keyParts v k) = k*25 := by
  apply perGate
  intro g _
  rw [append,unit,unit]

theorem switching_rows (v : Version) (k : ℕ) (same : Same) :
    bill single (switching v k same) + omitted (direct v k) same (keyParts v k) = 53*k+13 := by
  have first : bill single (across k fun g => [⟨block (26*g) 13,1,false⟩]) = k*13 := by
    apply perGate
    intro g _
    rw [cons,nil,charge,unit,Nat.add_zero]
  have last : bill single (across k fun g => [⟨[26*g+13],1,false⟩]) = k*1 := by
    apply perGate
    intro g _
    rfl
  have middle : cost single (grouped k 26 0 14) = k*14 :=
    perGate _ _ fun _ _ => unit _ _
  have net := savings (direct v k) same (keyParts v k) single 1 (fun _ _ => rfl)
  rw [key_sources] at net
  unfold bill at first last ⊢
  simp only [switching,append,first,last,cons,nil,charge,middle,unit]
  omega

theorem switching_bound (v : Version) (k : ℕ) (same : Same) :
    bill single (switching v k same) ≤ 53*k+13 :=
  (Nat.le_add_right _ _).trans_eq (switching_rows v k same)

theorem switching_exact (v : Version) (k : ℕ) (same : Same)
    (ok : Distinct (direct v k) same (keyParts v k)) :
    bill single (switching v k same) = 53*k+13 := by
  simpa only [omitted,unchanged ok,Nat.sub_self,Nat.add_zero] using switching_rows v k same

end
end FormalProof4FHE.HasteBoots.HayateOpeningCosts
