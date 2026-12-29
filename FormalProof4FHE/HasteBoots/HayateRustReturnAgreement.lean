module
public import FormalProof4FHE.HasteBoots.HayateRustReturnCheck

@[expose] public section
/-!
# All observations of a returned value coincide
-/
namespace FormalProof4FHE.HasteBoots.HayateRustReturnAgreement

open HayateRustMir HayateRustCalls HayateRustLocals HayateRustAssignments
open HayateRustSource HayateRustCells HayateRustFrozen HayateRustReturnValues
open HayateRustUnmarked (Clear)
open HayateRustReturnCheck
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {α : Type} {a : Call α} {bank : Bank α} {model : Model α}
    {i j k pc : Nat} {ref : SiteRef} {ops : List Instruction} {op : Instruction}
    {b : Block} {v last : Value α} {vs ws : List (Value α)}
    {n : Need} {write : Option Term}
/-- The list includes a direct write, the register observation at return,
    or both. Empty lists leave the result to the local computation. -/
def Same (vs : List (Value α)) := ∀ x ∈ vs, ∀ y ∈ vs, x = y

theorem Same.unique (h : ∀ x ∈ vs, x = v) : Same vs :=
  fun x hx y hy => (h x hx).trans (h y hy).symm

theorem Same.one (v : Value α) : Same [v] :=
  Same.unique (v := v) (fun _ h => List.mem_singleton.mp h)

theorem Same.finish (h : Same vs) (v : Value α) :
    HayateRustReturnValues.finish vs v = some (vs.head?.getD v) := by
  unfold HayateRustReturnValues.finish
  apply ite_eq_left
  cases vs with
  | nil => intro x hx; cases hx
  | cons x xs => exact h x List.mem_cons_self

def Holds (bank : Bank α) (last : Value α) (vs : List (Value α)) : Need → Prop
  | .silent => vs = []
  | .register => ∀ x ∈ vs, x = ((bank 0).getD .hole).value
  | .last => ∀ x ∈ vs, x = last
  | .any => Same vs
  | .reject => True

theorem weaker {expected actual : Need} (ok : expected.permits actual = true)
    (h : Holds bank last vs actual) : Holds bank last vs expected := by
  simp only [Need.permits,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,bne_iff_ne] at ok
  rcases ok with ⟨ne,rfl|rfl⟩
  · cases actual with
    | silent => change vs = [] at h;rw [h];intro x hx;cases hx
    | register | last => exact Same.unique h
    | any => exact h
    | reject => exact False.elim (ne rfl)
  exact h

theorem fresh (hi : i < 183) (h : Holds bank v vs (entry i pc)) :
    Holds bank last vs (entry i pc) := by
  have checked : (List.range 183).all (fun n => (afterDigest n).1 != .last) = true := by
    decide +kernel
  have good := bne_iff_ne.mp (List.all_eq_true.mp checked _ (List.mem_range.mpr hi))
  have ne : entry i pc ≠ .last := by
    unfold entry
    split
    · decide
    dsimp only
    split
    · exact good
    decide
  generalize entry i pc = q at ne h ⊢
  cases q <;> first | exact h | exact False.elim (ne rfl)
def edits (model : Model α) (i : Nat) (a : Call α) (bank : Bank α)
    (ref : SiteRef) (v : Value α) :=
  let raw := (source model i a bank ref).flatMap (written a)
  if returnsReset i ref.letter || forwardsDigest i ref.letter then
    (if i = profileHash.id then Value.fields [v] else v) :: raw else raw

theorem no_edits (good : Clear bank) (off : origin i ref = .none) :
    edits model i a bank ref v = [] := by
  unfold origin at off
  dsimp only at off
  unfold edits
  dsimp only
  split at off
  · split at off <;> contradiction
  rename_i skip
  rw [ite_eq_right skip]
  split at off <;> try contradiction
  split at off
  · exact HayateRustUnmarked.local_unmarked (by assumption) good
  contradiction
theorem forwarded {d : Nat} {rhs : Rhs}
    (h : Holds (assign model a (.put d rhs) write bank last) v vs n) :
    Holds bank last vs (carry (.put d rhs) write n) := by
  cases n with
  | silent | any | reject => exact h
  | last => exact Same.unique h
  | register =>
    cases d with
    | succ d =>
      simpa [carry,Holds,assign,output] using h
    | zero =>
      simp only [carry]
      split
      · simpa [Holds,assign,output,calculate,dependencies,compute,Cell.value] using h
      exact Same.unique h

theorem unchanged (h : Holds bank v vs n) :
    Holds bank last vs (carry (.visit ref) none n) := by
  cases n <;> first | exact h | exact Same.unique h

theorem invoked {d : Nat} {how : Poll} {worker : Option SiteRef}
    (h : Holds (assign model a (.invoke ref d how worker) write bank v) v vs n) :
    Holds bank last vs (carry (.invoke ref d how worker) write n) := by
  cases n with
  | silent | any | reject => exact h
  | last => exact Same.unique h
  | register =>
    cases d with
    | zero => exact Same.unique h
    | succ d => simpa [carry,Holds,assign,output] using h
theorem digest (off : origin i ref = .digest) (good : Clear bank) :
    edits model i a bank ref v = [if i = profileHash.id then .fields [v] else v] := by
  unfold origin at off
  dsimp only at off
  split at off
  · rename_i active
    split at off
    · rename_i plain
      simp only [edits,active,ite_true,HayateRustUnmarked.local_unmarked (i := i) (ref := ref) plain good]
    contradiction
  split at off <;> try contradiction
  split at off <;> contradiction

theorem register (off : origin i ref = .register) :
    edits model i a bank ref v = [((bank 0).getD .hole).value] := by
  unfold origin at off
  dsimp only at off
  split at off
  · split at off <;> contradiction
  rename_i skip
  unfold edits
  dsimp only
  rw [ite_eq_right skip]
  split at off
  · rename_i found
    rw [source,readArgs,found]
    rfl
  · contradiction
  split at off <;> contradiction

theorem zero (off : origin i ref = .zero) :
    Same (edits model i a bank ref v) := by
  unfold origin at off
  dsimp only at off
  split at off
  · split at off <;> contradiction
  rename_i skip
  unfold edits
  dsimp only
  rw [ite_eq_right skip]
  split at off
  · contradiction
  · rename_i found
    rw [source,readArgs,found]
    simp only [List.map_cons,List.map_nil,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,mask]
    split
    all_goals
      simp only [compute,Cell.unary,written]
      split
      · exact Same.one _
      · intro x hx;cases hx
  split at off <;> contradiction
theorem observed (good : Clear bank) (h : Holds bank v vs n) :
    Holds bank last (edits model i a bank ref v ++ vs) (observe i ref n) := by
  unfold observe
  cases found : origin i ref with
  | none =>
    rw [no_edits good found,List.nil_append]
    exact unchanged (ref := ref) h
  | digest =>
    rw [digest found good]
    cases n with
    | silent =>
      change vs = [] at h
      rw [h]
      exact Same.one _
    | last =>
      dsimp only
      split
      · trivial
      apply Same.unique (v := v)
      intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · rfl
      exact h _ hx
    | _ => trivial
  | register =>
    rw [register found]
    cases n with
    | silent =>
      change vs = [] at h
      rw [h]
      exact fun _ hx => List.mem_singleton.mp hx
    | _ => trivial
  | zero =>
    cases n with
    | silent =>
      change vs = [] at h
      rw [h,List.append_nil]
      exact zero found
    | _ => trivial
  | reject => cases n <;> trivial
theorem at_entry (hi : i < 183) (h : Holds bank last vs (entry i 1)) : Same vs := by
  have start := beq_iff_eq.mp (Bool.and_eq_true_iff.mp (HayateRustReturnCheck.all hi)).1
  rw [start] at h
  split at h
  · change vs = [] at h
    rw [h]
    intro x hx;cases hx
  exact h

theorem local_empty (flag : localResult i = true)
    (h : Holds bank last vs (entry i 1)) : vs = [] := by
  rw [entry,ite_eq_left (Or.inr flag)] at h
  exact h

theorem unit_empty (unit : returnsUnit i = true)
    (h : Holds bank last vs (entry i 1)) : vs = [] :=
  local_empty (i := i) (by simp [localResult,unit]) h
end
end FormalProof4FHE.HasteBoots.HayateRustReturnAgreement
