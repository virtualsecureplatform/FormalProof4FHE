module
public import FormalProof4FHE.HasteBoots.WhirHonestBranchRisk

@[expose] public section
/-! Sum disjoint restricted choices and reuse the same indices across allowed replies. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestBranchTree
open InputIndexedOracle NativeTranscript
open OracleProgram (Program run)
open WhirSharedMachine (shared)
open WhirGroundQueries (answer)
open WhirHonestNonceScope (Guarded)
open WhirHonestLocalScope (allowed)
open WhirHonestAdaptivePlan (cost)
open WhirHonestBranchReplay (reads)
open scoped Classical
noncomputable section

variable {X : Type}

/-- Reply-dependent costs can differ. Each distinct continuation receives its own index range. -/
structure Cover (p : Program X) where
  size : ℕ
  code : ℕ → Program X
  safe : ∀ i, Guarded (code i)
  replay : ∀ w, ∃ i < size, answer (code i) w = answer p w ∧ cost (code i) w = reads w p

variable {D : Type} [Fintype D] (f : D → Program X) (c : ∀ y, Cover (f y))

def total := ∑ z : Set.range f, (c (Classical.choose z.property)).size

def merge [Nonempty D] (i : ℕ) : Program X :=
  let I := Σ z : Set.range f, Fin (c (Classical.choose z.property)).size
  if h : i < Fintype.card I then
    let a := (Fintype.equivFin I).symm ⟨i,h⟩
    (c (Classical.choose a.1.property)).code a.2.val
  else (c (Classical.choice (inferInstance : Nonempty D))).code 0

theorem safeMerge [Nonempty D] (i : ℕ) : Guarded (merge f c i) := by
  unfold merge
  dsimp only
  split
  · exact (c _).safe _
  · exact (c _).safe _

theorem replayMerge [Nonempty D] (y : D) (w : World) :
    ∃ i < total f c, answer (merge f c i) w = answer (f y) w ∧
      cost (merge f c i) w = reads w (f y) := by
  let z : Set.range f := ⟨f y,y,rfl⟩
  let d := Classical.choose z.property
  have eq : f d = f y := Classical.choose_spec z.property
  obtain ⟨j,hj,hit⟩ := (c d).replay w
  let I := Σ z : Set.range f, Fin (c (Classical.choose z.property)).size
  let a : I := ⟨z,j,hj⟩
  let e := Fintype.equivFin I
  have sz : Fintype.card I = total f c := by simp only [I,Fintype.card_sigma,Fintype.card_fin,total]
  refine ⟨(e a).val, (e a).isLt.trans_eq sz,?_⟩
  have same : merge f c (e a).val = (c d).code j := by
    unfold merge
    dsimp only
    rw [dite_eq_left (e a).isLt]
    change (c (Classical.choose (e.symm (e a)).1.property)).code (e.symm (e a)).2.val = _
    rw [Equiv.symm_apply_apply]
  rw [same,← eq]
  exact hit

def maximum := Finset.univ.sup (fun y => (c y).size)

theorem below (y : D) : (c y).size ≤ maximum f c :=
  Finset.le_sup (f := fun d => (c d).size) (Finset.mem_univ y)

def readCover (x : Input) (off n : ℕ) (next : Input → Program X)
    (sub : ∀ y, Cover (next y)) : Cover (.read x off n next) := by
  let f := fun d : Fin n → Byte => next (List.ofFn d)
  let c : ∀ d, Cover (f d) := fun d => sub (List.ofFn d)
  by_cases h : allowed x
  · refine ⟨maximum f c,
      fun j => .read x off n (fun y => (sub y).code j),?_,?_⟩
    · intro j w o mem
      rw [run,ObservationReplay.run_bind] at mem
      rcases List.mem_append.mp mem with first|rest
      · obtain rfl := List.mem_singleton.mp first
        exact h
      · exact (sub _).safe j w o rest
    · intro w
      let y := block (shared w) x off n
      obtain ⟨j,lt,eq,size⟩ := (c y).replay w
      refine ⟨j,lt.trans_le (below f c y),?_⟩
      unfold answer cost
      rw [run,run,ObservationReplay.run_bind,ObservationReplay.run_bind,reads,ite_eq_left h]
      exact ⟨eq,by rw [List.length_append]; exact congrArg (1 + ·) size⟩
  · refine ⟨total f c,merge f c,safeMerge f c,?_⟩
    intro w
    obtain ⟨j,lt,eq,size⟩ := replayMerge f c (block (shared w) x off n) w
    refine ⟨j,lt,?_,?_⟩
    · unfold answer
      rw [run,ObservationReplay.run_bind]
      exact eq
    · rw [reads,ite_eq_right h,zero_add]
      exact size

def hashCover (x : Input) (next : (Fin 64 → Byte) → Program X)
    (sub : ∀ y, Cover (next y)) : Cover (.hash x next) := by
  -- Keep the kernel from unfolding the enumeration of the whole digest space.
  letI := Fintype.ofFinite (Fin 64 → Byte)
  let f := next
  let c : ∀ d, Cover (f d) := sub
  by_cases h : allowed x
  · refine ⟨maximum f c,
      fun j => .hash x (fun y => (sub y).code j),?_,?_⟩
    · intro j w o mem
      rw [run,ObservationReplay.run_bind] at mem
      rcases List.mem_append.mp mem with first|rest
      · obtain rfl := List.mem_singleton.mp first
        exact h
      · exact (sub _).safe j w o rest
    · intro w
      let y := sha512 (shared w) x
      obtain ⟨j,lt,eq,size⟩ := (c y).replay w
      refine ⟨j,lt.trans_le (below f c y),?_⟩
      unfold answer cost
      rw [run,run,ObservationReplay.run_bind,ObservationReplay.run_bind,reads,ite_eq_left h]
      exact ⟨eq,by rw [List.length_append]; exact congrArg (1 + ·) size⟩
  · refine ⟨total f c,merge f c,safeMerge f c,?_⟩
    intro w
    obtain ⟨j,lt,eq,size⟩ := replayMerge f c (sha512 (shared w) x) w
    refine ⟨j,lt,?_,?_⟩
    · unfold answer
      rw [run,ObservationReplay.run_bind]
      exact eq
    · rw [reads,ite_eq_right h,zero_add]
      exact size

def tree : (p : Program X) → Cover p
  | .pure a => ⟨1,fun _ => .pure a,fun _ => WhirHonestNonceScope.blank _,
      fun _ => ⟨0,Nat.zero_lt_one,rfl,rfl⟩⟩
  | .start _ tail =>
    let t := tree tail
    ⟨t.size,t.code,t.safe,by
      intro w
      obtain ⟨i,lt,eq,size⟩ := t.replay w
      refine ⟨i,lt,?_,size⟩
      unfold answer
      rw [run,ObservationReplay.run_bind]
      exact eq⟩
  | .read x off n next => readCover x off n next (fun y => tree (next y))
  | .hash x next => hashCover x next (fun y => tree (next y))

end
end FormalProof4FHE.HasteBoots.WhirHonestBranchTree
