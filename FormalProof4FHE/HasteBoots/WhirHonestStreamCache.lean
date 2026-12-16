module
public import FormalProof4FHE.HasteBoots.WhirHonestLiveOptimum

@[expose] public section
/-! Replay a guarded preparation with one prefix read per distinct stream. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStreamCache
open InputIndexedOracle NativeTranscript
open OracleProgram (Program run)
open WhirSharedMachine (shared asDigest)
open WhirGroundQueries (answer)
open WhirLifetimeSearch (path member)
open WhirHonestLocalScope (allowed)
open WhirHonestNonceScope (Guarded cleanFor)
open WhirHonestAdaptivePlan (cost value charge result)
open scoped Classical
noncomputable section

def key : Observation → Input
  | .start x | .output x _ _ | .hash x _ => x

def keys (l : List Observation) := (l.map key).toFinset

def extent : Observation → ℕ
  | .start _ => 0
  | .output _ off ys => off + ys.length
  | .hash _ _ => 64

variable {X : Type}

def span (p : Program X) :=
  (WhirPreludeCases.logs (WhirLogSelection.record p)).sup (fun l => l.toFinset.sup extent)

def load (n : ℕ) (seen : Finset Input) (cache : Input → Input) (x : Input) : Program Input :=
  if allowed x ∧ x ∉ seen then .read x 0 n Program.pure else .pure (cache x)

def slice (xs : Input) (off n : ℕ) : Input :=
  List.ofFn (fun i : Fin n => xs[off + i.val]?.getD 0)

def replay (n : ℕ) : Program X → Finset Input → (Input → Input) → Program X
  | .pure a,_,_ => .pure a
  | .start _ tail,s,c => replay n tail s c
  | .read x off m k,s,c => OracleProgram.bind (load n s c x) fun y =>
      replay n (k (slice y off m)) (insert x s) (Function.update c x y)
  | .hash x k,s,c => OracleProgram.bind (load n s c x) fun y =>
      replay n (k (asDigest y)) (insert x s) (Function.update c x y)

def packed (p : Program X) := replay (span p) p ∅ (fun _ => [])

variable (n : ℕ) (s : Finset Input) (c : Input → Input) (x : Input)

private theorem safeLoad : Guarded (load n s c x) := by
  unfold load
  split
  · rename_i h
    intro w o mem
    rw [run,ObservationReplay.run_bind] at mem
    rcases List.mem_append.mp mem with first|rest
    · obtain rfl := List.mem_singleton.mp first
      exact h.1
    · cases rest
  · exact WhirHonestNonceScope.blank _

private theorem safe (p : Program X) : Guarded (replay n p s c) := by
  induction p generalizing s c with
  | pure => exact WhirHonestNonceScope.blank _
  | start _ _ ih => exact ih s c
  | read x off m k ih | hash x k ih =>
    rw [replay]
    exact WhirHonestNonceScope.chain (safeLoad n s c x) (fun _ => ih _ _ _)

theorem guarded (p : Program X) : Guarded (packed p) := safe _ _ _ _

def current (w : World) := ∀ z ∈ s, c z = bytes (shared w) z 0 n

private theorem fetched (w : World) (ok : current n s c w) (hx : allowed x) :
    value (load n s c x) w = bytes (shared w) x 0 n ∧
      cost (load n s c x) w = if x ∈ s then 0 else 1 := by
  by_cases h : x ∈ s
  · rw [load,ite_eq_right (fun t => t.2 h),ite_eq_left h]
    exact ⟨ok x h,rfl⟩
  · rw [load,ite_eq_left ⟨hx,h⟩,ite_eq_right h]
    exact ⟨rfl,rfl⟩

private theorem update (w : World) (ok : current n s c w) :
    current n (insert x s) (Function.update c x (bytes (shared w) x 0 n)) w := by
  intro y hy
  by_cases h : y = x
  · subst y
    simp
  · rw [Function.update_of_ne h]
    exact ok _ ((Finset.mem_insert.mp hy).resolve_left h)

private theorem part (w : World) (off m : ℕ) (h : off + m ≤ n) :
    slice (bytes (shared w) x 0 n) off m = bytes (shared w) x off m := by
  unfold slice bytes
  apply congrArg List.ofFn
  funext i
  have lt : off + i.val < n := by omega
  simp [lt,block]

private theorem digest (w : World) (h : 64 ≤ n) :
    asDigest (bytes (shared w) x 0 n) = sha512 (shared w) x := by
  funext i
  have lt : i.val < n := i.isLt.trans_le h
  simp [asDigest,bytes,lt,block,shake,shared,sha512]

private theorem pay (t : Finset Input) :
    (if x ∈ s then 0 else 1) + (t \ insert x s).card = (insert x t \ s).card := by
  by_cases h : x ∈ s
  · rw [ite_eq_left h,zero_add,Finset.insert_eq_of_mem h]
    congr 1
    ext y
    simp only [Finset.mem_sdiff,Finset.mem_insert]
    grind
  · have eq : insert x t \ s = insert x (t \ insert x s) := by
      ext y
      simp only [Finset.mem_sdiff,Finset.mem_insert]
      grind
    rw [ite_eq_right h,eq,Finset.card_insert_of_notMem (by simp),Nat.add_comm]

def valid (l : List Observation) := ∀ o ∈ l, cleanFor allowed o ∧ extent o ≤ n

private theorem step (p : Program X) (w : World) (ok : current n s c w)
    (hv : valid n (path p w)) :
    value (replay n p s c) w = value p w ∧ cost (replay n p s c) w ≤ (keys (path p w) \ s).card := by
  unfold valid path at hv
  unfold path
  induction p generalizing s c with
  | pure => exact ⟨rfl,Nat.zero_le _⟩
  | start x tail ih =>
    rw [run,ObservationReplay.run_bind] at hv
    obtain ⟨eq,le⟩ := ih s c ok (fun o h => hv o (List.mem_append_right _ h))
    rw [replay]
    unfold value
    rw [run,ObservationReplay.run_bind]
    refine ⟨eq,le.trans (Finset.card_le_card (Finset.sdiff_subset_sdiff ?_ (Finset.Subset.refl _)))⟩
    unfold keys
    rw [List.map_append,List.toFinset_append]
    exact Finset.subset_union_right
  | read x off m k ih =>
    rw [run,ObservationReplay.run_bind] at hv
    let y := bytes (shared w) x off m
    let o := Observation.output x off y
    have head := hv o (List.mem_append_left _ (List.mem_singleton_self _))
    have len : off + m ≤ n := by simpa [o,extent,y,bytes] using head.2
    obtain ⟨readEq,size⟩ := fetched n s c x w ok head.1
    obtain ⟨eq,le⟩ := ih y _ _ (update n s c x w ok) (fun z h => hv z (List.mem_append_right _ h))
    rw [replay,result,charge,readEq,size,part n x w off m len]
    refine ⟨eq.trans ?_,(Nat.add_le_add_left le _).trans ?_⟩
    · unfold value
      rw [run,ObservationReplay.run_bind]
      rfl
    · rw [run,ObservationReplay.run_bind,pay]
      change _ ≤ (keys (o :: (run (k y) (shared w)).run.2) \ s).card
      simp only [keys,List.map_cons,List.toFinset_cons]
      exact le_rfl
  | hash x k ih =>
    rw [run,ObservationReplay.run_bind] at hv
    let y := sha512 (shared w) x
    let o := Observation.hash x (List.ofFn y)
    have head := hv o (List.mem_append_left _ (List.mem_singleton_self _))
    have len : 64 ≤ n := head.2
    obtain ⟨readEq,size⟩ := fetched n s c x w ok head.1
    obtain ⟨eq,le⟩ := ih y _ _ (update n s c x w ok) (fun z h => hv z (List.mem_append_right _ h))
    rw [replay,result,charge,readEq,size,digest n x w len]
    refine ⟨eq.trans ?_,(Nat.add_le_add_left le _).trans ?_⟩
    · unfold value
      rw [run,ObservationReplay.run_bind]
      rfl
    · rw [run,ObservationReplay.run_bind,pay]
      change _ ≤ (keys (o :: (run (k y) (shared w)).run.2) \ s).card
      simp only [keys,List.map_cons,List.toFinset_cons]
      exact le_rfl

theorem exactReplay (p : Program X) (guard : Guarded p) (w : World) :
    answer (packed p) w = answer p w ∧ cost (packed p) w ≤ (keys (path p w)).card := by
  have hv : valid (span p) (path p w) := by
    intro o ho
    exact ⟨guard (shared w) o ho,(Finset.le_sup (f := extent) (List.mem_toFinset.mpr ho)).trans
      (Finset.le_sup (f := fun l => l.toFinset.sup extent) (member p w))⟩
  obtain ⟨eq,le⟩ := step (span p) ∅ (fun _ => []) p w (by simp [current]) hv
  rw [Finset.sdiff_empty] at le
  exact ⟨eq,le⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestStreamCache
