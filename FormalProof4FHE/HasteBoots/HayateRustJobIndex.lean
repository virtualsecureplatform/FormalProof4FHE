module
public import FormalProof4FHE.HasteBoots.HayateRustSchedules
public import FormalProof4FHE.HasteBoots.HayateRustMarshal

@[expose] public section
/-!
# Recover indexed Rayon work from an arbitrary complete linearization
-/
namespace FormalProof4FHE.HasteBoots.HayateRustJobIndex

open HayateRustCalls
open HayateRustMarshal (store)
open HayateRustSchedules (number)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {α : Type} {n j : Nat} {bs : List (Call α)} {c : Call α}
/-- An indexed worker is selected exactly once for each group. The
    input may propose an encounter order. A proposal that repeats or
    misses a group falls back to producer order. -/
structure Workers (α : Type) where
  order : List Nat
  worker : Nat → Call α

def selected (w : Workers α) (n : Nat) : List Nat :=
  if w.order.Perm (List.range n) then w.order else List.range n

def jobs (w : Workers α) (n : Nat) : List (Call α) :=
  (selected w n).map fun i => store (w.worker i) 1 (number i)

def scheduled (n : Nat) (bs : List (Call α)) :=
  (bs.map (fun c => c.arg 1)).Perm ((List.range n).map number)

theorem complete (w : Workers α) (n : Nat) : scheduled n (jobs w n) := by
  have p : (selected w n).Perm (List.range n) := by
    unfold selected
    split
    · assumption
    · exact .refl _
  unfold scheduled jobs
  rw [List.map_map]
  exact p.map number

def index (c : Call α) := ((c.arg 1).get 0).num

def recover (bs : List (Call α)) (seed : Call α) : Workers α :=
  ⟨bs.map index,fun i => (bs.find? (fun x => index x == i)).getD seed⟩

theorem order (ok : scheduled n bs) : (bs.map index).Perm (List.range n) := by
  have p := ok.map (fun v => (v.get 0).num)
  rw [List.map_map,List.map_map] at p
  change (bs.map index).Perm ((List.range n).map id) at p
  rwa [List.map_id] at p

theorem ticket (ok : scheduled n bs) (mem : c ∈ bs) : c.arg 1 = number (index c) := by
  have used := ok.subset (List.mem_map_of_mem (f := fun x => x.arg 1) mem)
  obtain ⟨i,_,eq⟩ := List.mem_map.mp used
  unfold index
  rw [← eq]
  rfl

theorem find (unique : (bs.map index).Nodup) (mem : c ∈ bs) :
    bs.find? (fun x => index x == index c) = some c := by
  induction bs with
  | nil => cases mem
  | cons x xs ih =>
    simp only [List.map_cons,List.nodup_cons] at unique
    rcases List.mem_cons.mp mem with eq|rest
    · subst c
      simp
    have diff : index x ≠ index c :=
      fun eq => unique.1 (eq.symm ▸ List.mem_map_of_mem rest)
    simpa [diff] using ih unique.2 rest
theorem restore (ok : scheduled n bs) (mem : c ∈ bs) :
    store c 1 (number (index c)) = c := by
  rw [← ticket ok mem]
  suffices same : (fun i => if i = 1 then c.arg 1 else c.arg i) = c.arg by
    simp only [store,same]
  funext i
  by_cases eq : i = 1 <;> simp [eq]

/-- The indexed representation recovers the full original call at
    each position, including the erased fields of that call. -/
theorem roundtrip (ok : scheduled n bs) (seed : Call α) :
    jobs (recover bs seed) n = bs := by
  have p := order ok
  have unique := p.symm.nodup_iff.mp List.nodup_range
  have eq : selected (recover bs seed) n = bs.map index := ite_eq_left p
  rw [jobs,eq,List.map_map]
  conv => rhs; rw [← List.map_id (l := bs)]
  apply List.map_congr_left
  intro x mem
  simp only [Function.comp_apply,recover,find unique mem,Option.getD_some,id_eq]
  exact restore ok mem
end
end FormalProof4FHE.HasteBoots.HayateRustJobIndex
