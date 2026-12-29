module
public import FormalProof4FHE.HasteBoots.HayateRustPrivacy

@[expose] public section
/-!
# Detect frame-local computations without a direct write to the return place
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUnmarked

open HayateRustMir HayateRustCalls HayateRustLocals HayateRustAssignments
open HayateRustSource HayateRustCells HayateRustFrozen HayateRustReturnValues
open HayateRustPrivacy (places)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {α : Type} {x : Cell α} {a : Call α} {model : Model α} {bank : Bank α}
    {n i k : Nat} {ret : Value α} {t : Term} {op : Instruction} {write : Option Term}
    {b : Block} {ref : SiteRef}
def clear : Cell α → Prop
  | .result _ | .zeroResult _ => False
  | .pair x y | .prepend x y => clear x ∧ clear y
  | .present x => clear x
  | _ => True

def Clear (bank : Bank α) := ∀ i, clear ((bank i).getD .hole)

theorem projected (ok : clear x) : clear (x.project n) := by
  induction n generalizing x with
  | zero =>
    cases x <;> first | trivial | exact ok.1
  | succ k ih =>
    cases k <;> cases x <;> first | trivial | exact ih ok.2 | exact ok.2

theorem lifted (ok : clear x) : clear (x.unary .liftFlag) := by
  cases x <;> first | trivial | exact ok
def term : Term → Bool
  | .unary .result _ | .unary .zeroResult _ => false
  | .unary _ t | .field _ t => term t
  | .binary _ x y => term x && term y
  | _ => true

theorem computed (good : Clear bank) (ok : term t = true) :
    clear (compute model a bank ret t) := by
  induction t with
  | reg n => exact good n
  | field i _ ih => exact projected (ih ok)
  | unary op v ih =>
    cases op <;> try cases ok
    all_goals first | exact ih ok | trivial | exact lifted (ih ok)
  | binary op x y ih₁ ih₂ =>
    obtain ⟨one,two⟩ := Bool.and_eq_true_iff.mp ok
    cases op <;> first | trivial | exact And.intro (ih₁ one) (ih₂ two)
  | _ => trivial

theorem initial (p : Program) (a : Call α) : Clear (HayateRustFrozen.initial p a) := by
  intro n
  rw [HayateRustFrozen.initial]
  split <;> trivial

def safe : Option Term → Bool
  | none => true
  | some t => term t

theorem assigned (good : Clear bank) (ok : safe write = true) :
    Clear (assign model a op write bank ret) := by
  intro n
  rw [assign]
  cases output op with
  | none => exact good n
  | some d =>
    dsimp only
    by_cases r : n = d
    · rw [ite_eq_left r]
      cases write with
      | none => trivial
      | some t =>
        simp only [Option.bind_some,calculate]
        by_cases ready : ∀ j ∈ dependencies t, (bank j).isSome = true
        · rw [ite_eq_left ready]
          exact computed good ok
        rw [ite_eq_right ready]
        trivial
    rw [ite_eq_right r]
    exact good n
def localSite (i : Nat) (r : SiteRef) :=
  ((HayateRustSource.registers i).operands r.point).all term

def independent (i : Nat) :=
  (methods i).blocks.all fun b =>
    (List.range b.instructions.length).all (fun k =>
      safe ((HayateRustSource.registers i).write b.number k)) &&
    (places b).all (localSite i)

theorem available (cert : independent i = true)
    (live : b ∈ (methods i).blocks) (bound : k < b.instructions.length) :
    safe ((HayateRustSource.registers i).write b.number k) = true :=
  List.all_eq_true.mp (Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp cert _ live)).1 _ (List.mem_range.mpr bound)

theorem local_unmarked (clean : localSite i ref = true) (good : Clear bank) :
    (source model i a bank ref).flatMap (written a) = [] := by
  apply List.flatMap_eq_nil_iff.mpr
  intro cell member
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp member
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hv
  have ok := List.all_eq_true.mp clean _ ht
  have same : mask ((a.arg 6).tag != 0) t = t := by
    cases t <;> try rfl
    rename_i operator _
    cases operator <;> first | rfl | contradiction
  rw [same]
  have ready := computed (model := model) (a := a) (ret := .fields []) good ok
  generalize compute model a bank (.fields []) t = x at ready ⊢
  cases x <;> first | rfl | contradiction

theorem unmarked (cert : independent i = true)
    (live : b ∈ (methods i).blocks) (hit : ref ∈ places b) (good : Clear bank) :
    (source model i a bank ref).flatMap (written a) = [] := by
  have reads := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp cert _ live)).2
  have clean := List.all_eq_true.mp reads _ hit
  exact local_unmarked clean good
end
end FormalProof4FHE.HasteBoots.HayateRustUnmarked
