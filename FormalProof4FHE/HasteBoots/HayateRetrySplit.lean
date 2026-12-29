module
public import FormalProof4FHE.HasteBoots.HayateRetryPositions

@[expose] public section
/-!
# Separating retries at a role boundary

All retries before the first switching entry belong to rotation.
The remaining ones have the local switching indices, shifted by
the unexpanded rotation length. The split counts duplicates.
-/
namespace FormalProof4FHE.HasteBoots.HayateRetrySplit

open HayateDrawPlan (Entry)
open HayateRetryPositions (Legal valid reciprocal stamp)
set_option maxHeartbeats 1000000

def shift (n : ℕ) (is : List ℕ) := is.map (n + ·)

variable (xs ys : List Entry)

theorem right (i : ℕ) : (xs ++ ys)[xs.length+i]? = ys[i]? := by
  rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]

theorem bound {is : List ℕ} (ok : Legal xs is) {i : ℕ} (hi : i ∈ is) : i < xs.length :=
  (List.getElem?_eq_some_iff.mp (ok.2 i hi)).choose

theorem late (is : List ℕ) (h : Legal ys is) : Legal (xs ++ ys) (shift xs.length is) := by
  refine ⟨?_,?_⟩
  · simp only [shift,List.pairwise_map,Nat.add_le_add_iff_left]
    exact h.1
  intro j hj
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
  rw [right]
  exact h.2 i hi

theorem joined (is js : List ℕ) (a : Legal xs is) (b : Legal ys js) :
    Legal (xs ++ ys) (is ++ shift xs.length js) := by
  have h := late xs ys js b
  refine ⟨List.pairwise_append.mpr ⟨a.1,h.1,?_⟩,?_⟩
  · intro i hi j hj
    have lt := bound xs a hi
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hj
    omega
  intro i hi
  rcases List.mem_append.mp hi with hi|hi
  · rw [List.getElem?_append_left (bound xs a hi)]
    exact a.2 i hi
  exact h.2 i hi

theorem apart {is : List ℕ} (h : Legal (xs ++ ys) is) :
    ∃ a b, Legal xs a ∧ Legal ys b ∧ is = a ++ shift xs.length b := by
  induction is with
  | nil => exact ⟨[],[],by simp [Legal],by simp [Legal],rfl⟩
  | cons i is ih =>
    obtain ⟨hit,ok,le⟩ := (valid _ _ _).mp h
    obtain ⟨a,b,ha,hb,rfl⟩ := ih ok
    by_cases low : i < xs.length
    · rw [List.getElem?_append_left low] at hit
      exact ⟨i::a,b,(valid _ _ _).mpr
        ⟨hit,ha,fun j hj => le j (List.mem_append_left _ hj)⟩,hb,rfl⟩
    have e : a = [] := by
      cases a with
      | nil => rfl
      | cons j js =>
        have lt := bound xs ha (List.mem_cons_self (a := j))
        have lower := le j (List.mem_cons_self ..)
        omega
    subst a
    rw [List.getElem?_append_right (by omega)] at hit
    refine ⟨[],(i - xs.length) :: b,by simp [Legal],(valid _ _ _).mpr ⟨hit,hb,?_⟩,?_⟩
    · intro j hj
      have lower := le (xs.length+j) (List.mem_append_right _ (List.mem_map.mpr ⟨j,hj,rfl⟩))
      omega
    simp only [List.nil_append,shift,List.map_cons,Nat.add_sub_cancel' (Nat.le_of_not_lt low)]

def before (split : ℕ) (is : List ℕ) := (is.filter (· < split)).length

theorem counted (is js : List ℕ) (a : Legal xs is) :
    before xs.length (is ++ shift xs.length js) = is.length := by
  have keep : is.filter (· < xs.length) = is :=
    List.filter_eq_self.mpr fun i hi => decide_eq_true (bound xs a hi)
  have skip : (shift xs.length js).filter (· < xs.length) = [] := by
    rw [List.filter_eq_nil_iff]
    intro i hi
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
    simp
  rw [before,List.filter_append,keep,skip,List.append_nil]

theorem append (a b : List ℕ) (n : ℕ) :
    stamp n (a ++ b) = stamp n a ++ stamp (n + a.length) b := by
  induction a generalizing n with
  | nil => rfl
  | cons i is ih =>
    rw [List.cons_append,stamp,stamp,ih,List.length_cons,List.cons_append]
    rw [show n+1+is.length = n+(is.length+1) by omega]

theorem shifted (js : List ℕ) (offset n : ℕ) :
    stamp n (shift offset js) = shift offset (stamp n js) := by
  induction js generalizing n with
  | nil => rfl
  | cons j js ih =>
    simp only [shift,List.map_cons,stamp]
    unfold shift at ih
    rw [ih,show offset+j+n+1 = offset+(j+n+1) by omega]

theorem extra (js : List ℕ) (offset n : ℕ) :
    stamp (n+offset) js = shift offset (stamp n js) := by
  induction js generalizing n with
  | nil => rfl
  | cons j js ih =>
    rw [stamp,stamp,show n+offset+1=n+1+offset by omega,ih]
    simp only [shift,List.map_cons,show j+(n+offset)+1 = offset+(j+n+1) by omega]

theorem report (a b : List ℕ) (n : ℕ) :
    stamp 0 (a ++ shift n b) =
      stamp 0 a ++ shift (n+a.length) (stamp 0 b) := by
  rw [append,shifted,extra]
  simp only [shift,List.map_map,Function.comp_def,Nat.add_assoc]

end FormalProof4FHE.HasteBoots.HayateRetrySplit
