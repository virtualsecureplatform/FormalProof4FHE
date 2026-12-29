module
public import FormalProof4FHE.HasteBoots.HayateRustEntrypoint

@[expose] public section
/-!
# Isolation of the private transcript from Rust control flow
-/
namespace FormalProof4FHE.HasteBoots.HayateRustIsolation

open HayateRustMir HayateRustCalls HayateRustLocals HayateRustAssignments
open HayateRustSource HayateRustCells HayateRustFrozen HayateRustInstructions
open HayateRustSwitches HayateRustProjectTags HayateRustOutcomes
open HayateRustJumps HayateRustRun HayateRustOperands
open HayateRustAvailable (Log)
open HayateRustMachinePath
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {α S : Type} {a c : Call α} {i n k : Nat}
    {r : Register} {bank : Bank α} {model : Model α}
    {op : Instruction} {ret : Value α} {ref : SiteRef}
/-- These two Aeneas procedures keep the transcript and its reader
history in the proof representation of their first argument. -/
def detached (i : Nat) : Prop := i = variablePoint.id ∨ i = quadraticSteps.id

def Matches (i : Nat) (a c : Call α) :=
  ∀ j, (detached i → j ≠ 0) → a.arg j = c.arg j

def safe (i : Nat) : Term → Bool
  | .arg j => !decide (detached i) || j != 0
  | .unary _ t | .field _ t | .less t _ => safe i t
  | .binary _ l r => safe i l && safe i r
  | _ => true

theorem clear (other : ¬ detached i) (t : Term) : safe i t = true := by
  induction t <;> simp_all [safe]

theorem write (i b n : Nat) :
    ∀ t, (HayateRustSource.registers i).write b n = some t → safe i t = true := by
  by_cases special : detached i
  · rcases special with rfl | rfl
    · intro _ h
      change none = some _ at h
      cases h
    · intro _ h
      change quadraticSteps.writes b n = _ at h
      unfold quadraticSteps.writes at h
      split at h <;> try (dsimp only at h;split at h)
      all_goals cases h <;> rfl
  exact fun t _ => clear special t

theorem initial_values (matchArgs : Matches i a c) :
    initial (HayateRustSource.registers i) a = initial (HayateRustSource.registers i) c := by
  funext d
  unfold initial
  split
  · rename_i mem
    rw [matchArgs _ (by rintro (rfl|rfl) <;> cases mem)]
  · rfl

theorem operands (i : Nat) (ref : SiteRef) (a : Call α) :
    (readArgs (HayateRustSource.registers i) a ref).all (safe i) = true := by
  by_cases special : detached i
  · rcases special with rfl | rfl
    · change ((variablePoint.arguments ref.point).map _).all _ = _
      unfold variablePoint.arguments
      split <;> rfl
    · change ((quadraticSteps.arguments ref.point).map _).all _ = _
      unfold quadraticSteps.arguments
      split <;> rfl
  exact List.all_eq_true.mpr (fun t _ => clear special t)

theorem computed (matchArgs : Matches i a c) {t : Term} (ok : safe i t = true) :
    compute model a bank ret t = compute model c bank ret t := by
  induction t <;> try rfl
  case arg j =>
    rw [compute,compute,matchArgs _ (by intro d;simpa [safe,d] using ok)]
  case unary _ _ ih | field _ _ ih | less _ _ ih => rw [compute,compute,ih ok]
  case binary _ _ _ ih₁ ih₂ =>
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp ok
    rw [compute,compute,ih₁ l,ih₂ r]
local notation "table" => HayateRustSource.registers

theorem read (matchArgs : Matches i a c) :
    readArgs (table i) a ref = readArgs (table i) c ref := by
  rw [readArgs,readArgs,matchArgs 6 (by intro; decide)]

theorem cells (matchArgs : Matches i a c) :
    (readArgs (table i) a ref).map (compute model a bank ret) =
      (readArgs (table i) c ref).map (compute model c bank ret) := by
  rw [read matchArgs]
  exact List.map_congr_left (fun t m => computed matchArgs (List.all_eq_true.mp (operands i ref c) t m))

theorem evaluated (matchArgs : Matches i a c) (b n : Nat) :
    ((table i).write b n).bind (calculate model a bank ret) =
      ((table i).write b n).bind (calculate model c bank ret) := by
  cases e : (table i).write b n with
  | none => rfl
  | some t =>
    simp only [Option.bind_some,calculate,computed (model := model) (bank := bank)
      (ret := ret) matchArgs (write i b n t e)]

theorem updated (matchArgs : Matches i a c) (b n : Nat) :
    assign model a op ((table i).write b n) bank ret =
      assign model c op ((table i).write b n) bank ret := by
  unfold assign
  rw [evaluated matchArgs]

theorem integer_eq (matchArgs : Matches i a c) (b n word : Nat) (rhs : Rhs) :
    integer model a bank r ((producers i).write b n) word rhs =
      integer model c bank r ((producers i).write b n) word rhs := by
  by_cases loose : detached i
  · rcases loose with rfl | rfl <;> cases rhs <;> rfl
  have cmp : ∀ t, HayateRustControlValues.read model a bank t =
      HayateRustControlValues.read model c bank t := by
    intro t
    rw [HayateRustControlValues.read,HayateRustControlValues.read,
      computed matchArgs (clear loose t)]
  cases rhs <;> simp only [integer,cmp]

theorem next (matchArgs : Matches i a c) (b n d word : Nat) (rhs : Rhs) :
    nextTag model a bank r (HayateRustSource.tags i) d ((producers i).write b n) word rhs =
      nextTag model c bank r (HayateRustSource.tags i) d ((producers i).write b n) word rhs := by
  rw [nextTag,nextTag,integer_eq matchArgs]

theorem outcome_eq (matchArgs : Matches i a c) (b n : Nat) (d : Call α) (how : Poll) :
    outcome model a bank ((table i).write b n) ((producers i).write b n) false d how =
      outcome model c bank ((table i).write b n) ((producers i).write b n) false d how := by
  cases how <;> simp only [outcome,stored,evaluated matchArgs]
end
end FormalProof4FHE.HasteBoots.HayateRustIsolation
