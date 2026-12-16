module
public import FormalProof4FHE.HasteBoots.WhirHonestTreeRisk

@[expose] public section
/-! All outputs compatible with the allowed streams of one shared world. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestViewOptions
open InputIndexedOracle NativeTranscript
open OracleProgram (Program)
open WhirHonestLocalScope (allowed)
open WhirGroundQueries (answer)
open WhirLogSelection (seen record chosen)
open WhirPreludeCases (logs)
open WhirLifetimeSearch (path member on_path value)
open scoped Classical
noncomputable section

variable {X : Type} (p : Program X)

def agree (w v : World) :=
  ∀ x, allowed x → ∀ i : ℕ, w (.inl (x,i)) = v (.inl (x,i))

def options (w : World) :=
  ((logs (record p)).image (chosen p)).filter (fun a => ∃ v, agree w v ∧ answer p v = a)

theorem possible (w : World) (a : X) :
    a ∈ options p w ↔ ∃ v, agree w v ∧ answer p v = a := by
  rw [options,Finset.mem_filter]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  obtain ⟨v,_,rfl⟩ := h
  exact Finset.mem_image.mpr ⟨_,member p v,value p v⟩

theorem contains (w : World) : answer p w ∈ options p w :=
  (possible p w _).mpr ⟨w,fun _ _ _ => rfl,rfl⟩

def footprint := (logs (record p)).biUnion seen

theorem determined (w v : World) (eq : ∀ c ∈ footprint p, w c = v c) :
    answer p w = answer p v := by
  have hit := (on_path p _ (member p w) w).mpr rfl
  have same := (on_path p _ (member p w) v).mp (fun c hc =>
    (eq c (Finset.mem_biUnion.mpr ⟨_,member p w,hc⟩)).symm.trans (hit c hc))
  change (OracleProgram.run p (WhirSharedMachine.shared w)).run.1 =
    (OracleProgram.run p (WhirSharedMachine.shared v)).run.1
  rw [← value,← value p v,same]

def keys := ((footprint p).image (fun c => c.elim Prod.fst Prod.fst)).filter allowed

def length := (footprint p).sup (fun c => c.elim (fun e => e.2 + 1) (fun _ => 0))

def chunk (w : World) (x : Input) := bytes w x 0 (length p)

def determines (t : Finset Input) :=
  ∀ w v : World, (∀ x ∈ t, chunk p w x = chunk p v x) → options p w = options p v

private theorem subset (w v : World) (h : ∀ x ∈ keys p, chunk p w x = chunk p v x) :
    options p w ⊆ options p v := by
  intro a ha
  obtain ⟨u,ok,rfl⟩ := (possible p w a).mp ha
  let z : World := fun c => c.elim
    (fun e => if allowed e.1 then v c else u c) (fun _ => u c)
  refine (possible p v _).mpr ⟨z,?_,determined p z u ?_⟩
  · intro x hx i
    exact (ite_eq_left hx).symm
  · rintro (⟨x,i⟩|e) hc
    · change (if allowed x then v _ else u _) = _
      split
      · rename_i hx
        have key : x ∈ keys p := Finset.mem_filter.mpr
          ⟨Finset.mem_image.mpr ⟨_,hc,rfl⟩,hx⟩
        have lt : i < length p := Finset.le_sup
          (f := fun c : Coordinate => c.elim (fun b => b.2 + 1) (fun _ => 0)) hc
        have same := congrFun (List.ofFn_injective (h x key)) ⟨i,lt⟩
        simp only [block,shake,zero_add] at same
        exact same.symm.trans (ok x hx i)
      · rfl
    · rfl

theorem sufficient : determines p (keys p) := by
  intro w v h
  exact Finset.Subset.antisymm (subset p w v h) (subset p v w (fun x hx => (h x hx).symm))

def essential := (keys p).filter fun x => ∃ w v, options p w ≠ options p v ∧
  ∀ y ∈ keys p, y ≠ x → chunk p w y = chunk p v y

theorem necessary (t : Finset Input) (sub : t ⊆ keys p) (ok : determines p t) :
    essential p ⊆ t := by
  intro x hx
  obtain ⟨_,w,v,ne,eq⟩ := Finset.mem_filter.mp hx
  by_contra miss
  exact ne (ok w v (fun y hy => eq y (sub hy) (by rintro rfl; exact miss hy)))

private theorem remove (t : Finset Input) (ok : determines p t) (x : Input)
    (skip : x ∈ keys p) (no : x ∉ essential p) : determines p (t.erase x) := by
  intro w v h
  let z : World := fun c => if c.elim Prod.fst Prod.fst = x then v c else w c
  have other (y : Input) (ne : y ≠ x) : chunk p w y = chunk p z y := by
    unfold chunk bytes
    apply congrArg List.ofFn
    funext i
    simp [block,shake,z,ne]
  have same : options p w = options p z := by
    by_contra diff
    exact no (Finset.mem_filter.mpr ⟨skip,w,z,diff,fun y _ => other y⟩)
  refine same.trans (ok z v ?_)
  intro y hy
  by_cases eq : y = x
  · subst y
    unfold chunk bytes
    apply congrArg List.ofFn
    funext i
    simp [block,shake,z]
  · exact (other y eq).symm.trans (h y (Finset.mem_erase.mpr ⟨eq,hy⟩))

theorem enough : determines p (essential p) := by
  have prune (d : Finset Input) (h : d ⊆ keys p \ essential p) :
      determines p (keys p \ d) := by
    induction d using Finset.induction_on with
    | empty => simpa using sufficient p
    | @insert x d fresh ih =>
      obtain ⟨key,no⟩ := Finset.mem_sdiff.mp (h (Finset.mem_insert_self x d))
      have eq : keys p \ insert x d = (keys p \ d).erase x := by
        ext y
        simp only [Finset.mem_sdiff,Finset.mem_insert,Finset.mem_erase]
        tauto
      rw [eq]
      exact remove p _ (ih (fun _ hy => h (Finset.mem_insert_of_mem hy))) x key no
  have eq : keys p \ (keys p \ essential p) = essential p := by
    ext x
    have sub : x ∈ essential p → x ∈ keys p := fun hx => (Finset.mem_filter.mp hx).1
    simp only [Finset.mem_sdiff]
    tauto
  have ok := prune _ (Finset.Subset.refl _)
  rw [eq] at ok
  exact ok

end
end FormalProof4FHE.HasteBoots.WhirHonestViewOptions
