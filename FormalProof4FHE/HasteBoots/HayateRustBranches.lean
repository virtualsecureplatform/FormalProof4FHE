module
public import FormalProof4FHE.HasteBoots.HayateRustProvenance
public import FormalProof4FHE.HasteBoots.HayateRustLocalSteps

@[expose] public section
/-!
# Preservation of a local assignment across a branch
-/
namespace FormalProof4FHE.HasteBoots.HayateRustBranches

open HayateRustMir HayateRustCalls HayateRustLocals HayateRustAssignments
open HayateRustProvenance HayateRustRun HayateRustOperands
open HayateRustAvailable (Log)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {α S : Type} {model : Model α} {a c : Call α} {m : Method} {q : Equations}
    {p : HayateRustAssignments.Program} {k : Partition} {pc dst : Nat} {b : Bool} {f : Locals}
    {j l : Journal α} {ref : SiteRef} {x y : S} {ts : Log α S} {invoke : Invoke α S}
def Current (k : Partition) (pc : Nat) (model : Model α) (a : Call α)
    (j : Journal α) (b : Bool) :=
  k.unset pc = true ∨ k.split.active model a (fetch j) = b

def Aligned (k : Partition) (pc : Nat) (model : Model α)
    (a : Call α) (f : Locals) (j : Journal α) :=
  ∀ b, Current k pc model a j b →
    k.allow pc b = true ∧ Represents f (solution k.split b k.table)

theorem Current.actual :
    Current k pc model a j (k.split.active model a (fetch j)) := .inr rfl

theorem Current.plain (h : Current k pc model a j b) (eq : k.split = .plain) :
    b = false := by
  rcases h with early | rfl
  · simp [Partition.unset,eq] at early
  · rw [eq]
    rfl

theorem Current.checked (h : Current k pc model a j b)
    (ok : valid p q m k = true) : path p q m k b = true := by
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp ok
  cases b
  · exact left
  rcases Bool.or_eq_true_iff.mp right with bad|good
  · cases h.plain (of_decide_eq_true bad)
  · exact good

theorem begin_frame (ok : valid p q m k = true) :
    Aligned k 1 model a (start p) j := by
  intro b h
  obtain ⟨first,_⟩ := Bool.and_eq_true_iff.mp (h.checked ok)
  obtain ⟨allowed,arg⟩ := Bool.and_eq_true_iff.mp first
  exact ⟨allowed,begin_ok arg⟩

theorem Current.after (h : Current k pc model a (record m j ref c) b)
    (unchanged : earlier k pc ref = true) :
    Current k pc model a j b := by
  rcases h with early|value
  · exact .inl early
  simp only [earlier,Bool.or_eq_true,decide_eq_true_eq,bne_iff_ne] at unchanged
  by_cases same : k.split = .count
  · rcases unchanged with (early|no)|diff
    · exact .inl early
    · contradiction
    · right
      have ne : (4 == ref.letter) = false := by simpa using Ne.symm diff
      simpa only [Split.active,same,Split.key,eval,fetch,record,ne,Bool.and_false,
        Bool.false_eq_true,ite_false] using value
  · right
    revert value
    cases t : k.split <;> first | exact fun h => h | contradiction

theorem Current.accepted {g : Guard} (h : Current k pc model a j b)
    (holds : g.admits (eval model a (fetch j) g.expr).tag = true) :
    may k pc b g = true := by
  rw [may]
  split
  next e =>
    rcases h with early | rfl
    · cases e.1.symm.trans early
    rw [Guard.admits,e.2.1,e.2.2,List.contains_cons,List.contains_nil,Bool.or_false] at holds
    rw [Split.active]
    exact beq_iff_eq.mpr (beq_iff_eq.mp holds).symm
  · rfl
def Feasible (k : Partition) (pc : Nat) (model : Model α) (a : Call α)
    (j : Journal α) (gs : List Guard) :=
  ∀ b, Current k pc model a j b → gs.all (may k pc b) = true

theorem Feasible.kept {gs : List Guard}
    (h : Feasible k pc model a j gs) (unchanged : earlier k pc ref = true) :
    Feasible k pc model a (record m j ref c) gs :=
  fun b hb => h b (hb.after unchanged)

theorem Aligned.restore (h : Aligned k pc model a f j)
    (unchanged : earlier k pc ref = true) :
    Aligned k pc model a f (record m j ref c) :=
  fun b hb => h b (hb.after unchanged)

theorem Aligned.write {op : Instruction} {v : Option Term}
    (h : Aligned k pc model a f j)
    (cert : ∀ b, k.allow pc b = true → assigned (solution k.split b k.table) op v = true) :
    Aligned k pc model a (update op v f) j := by
  intro b hb
  obtain ⟨allow,agree⟩ := h b hb
  exact ⟨allow,updated agree (cert _ allow)⟩

theorem Aligned.jump {gs : List Guard}
    (h : Aligned k pc model a f j)
    (cert : ∀ b, k.allow pc b = true → HayateRustProvenance.next k pc dst b gs = true)
    (used : Feasible k pc model a j gs) :
    Aligned k dst model a f j := by
  intro b hb
  obtain ⟨free,_⟩ := Bool.and_eq_true_iff.mp
    (cert _ (h _ Current.actual).1)
  have before : Current k pc model a j b := by
    rcases hb with unset|selected
    · simp only [unset,Bool.not_true,Bool.false_or] at free
      exact .inl free
    · exact .inr selected
  obtain ⟨allowed,agree⟩ := h _ before
  have move := (Bool.and_eq_true_iff.mp (cert _ allowed)).2
  rw [used _ before,Bool.not_true,Bool.false_or] at move
  exact ⟨move,agree⟩

theorem Aligned.test {g : Guard} (h : Aligned k pc model a f j)
    (cert : ∀ b, k.allow pc b = true → applies p q k.table k.split b g = true)
    (ok : Taken p model a (fetch j) f g) :
    HayateRustLocalSteps.condition q model a j g = true ∧
    ∀ b, Current k pc model a j b → may k pc b g = true := by
  obtain ⟨allow,agree⟩ := h _ Current.actual
  obtain ⟨checked,held⟩ := tested agree (cert _ allow) ok
  exact ⟨checked,fun _ now => now.accepted held⟩

theorem Aligned.read (h : Aligned k pc model a f j)
    (cert : ∀ b, k.allow pc b = true → site p q k pc b ref = true)
    (ok : Reads p model a (fetch j) f ref c) :
    inputs model a (fetch j) c 0 (q.operands ref) ∧ earlier k pc ref = true := by
  obtain ⟨allow,agree⟩ := h _ Current.actual
  obtain ⟨early,pass⟩ := Bool.and_eq_true_iff.mp (cert _ allow)
  exact ⟨supplied rfl agree pass ok,early⟩
end
end FormalProof4FHE.HasteBoots.HayateRustBranches
