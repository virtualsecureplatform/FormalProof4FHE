module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrSelectionInput

@[expose] public section
/-! Expose the representative vector on the checked path to selected_claims. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustUllbcHeap (Datum Heap Root)
open HayateRustUllbcHeap renaming Address → Addr
open HayateRustUllbcCall (Reply Request)
open HayateRustAccepted (Surface)
open HayateRustRoles (singleGate)
open HayateRustCalls (Call)
open HayateRustSource (count)
noncomputable section
set_option maxHeartbeats 6800000
set_option maxRecDepth 135000
namespace MachineCode.Blocks.Fresh
open Parents (Before)
open Loop (overwrite producer signal unequal same_value)
open Loop.Wiring renaming Kept → SavedSlots, Outer → OuterRef
open Loop.Wiring (Wired taken keyState keyFixed keyBody)
open Loop.Wiring.Prelude (Transition Walk Radix Other)
open Loop.Wiring.Prelude renaming Methods → PreludeMethods
open Loop.Wiring.Scratch (Hop Protected safeAt plainStep)
variable {α S : Type} {i j k l d n t u fn slot src dst : Nat}
    {lib : Imports S} {mem origin after m₀ m₁ m₂ m₃ : Heap}
    {xs rows digits : List Datum} {ptr : Addr} {api : Surface} {packet : Datum}
    {radix : Radix} {other : Other} {keep pcs : List Nat}
    {pick : Decode α S} {entry : Input α S} {solo : Bool}
open Erasure (State written)
open HayateRustUllbcStore (replace)
open HayateRustUllbcEffects (effects)
open HayateRustUllbcHashState (encode)
open HayateRustTokens (Token)
open Wire (Bytes)
open Loop.Wiring.Prelude (okValue)
variable {T : Type} {machine : Imports (State α T)}
    {start stop mid : State α T} {post : Heap} {x y : S} {pc : Option Nat}
    {fuel depth : Nat} {ans : Reply} {spec : ImportRecord}
    {test : Heap → Prop} {compute : PairMethod} {label : Bytes}
    {num width idx : Nat} {tr : Addr} {ns : List Nat} {vals : List Datum}
    {ops : List Token} {f : PureFn} {v : Datum}
open Loop.Wiring.Prelude (ReadOnly)
open HayateRustUllbcRelocate (value push pop)
open HayateRustUllbcRelocate renaming address → migrate
variable {pp : Addr} {q : Datum}
open Loop (Incoming uniqueFrom)
variable {ps : List (Passage S)} {p p' e : Passage S} {back : Incoming} {ev : Receipt}
    {a : Call α} {id tag : Nat}
open HayateRustUllbcEval (tagOrBits)
open HayateRustEntry (Entry)
open Parents (Nested Sends carries apart reborrow keeps)
open HayateRustUllbcEffects (base destination)
open HayateRustUllbcStore (away root_eq)
variable {ver : Entry} {b : Bool}
    {more dead cleanup marks₀ : List Nat} {inner m : Heap} {tx ℓ : Nat}

open Loop (Word)
variable {w h n₀ : Nat} {op : Nat → Datum} {r : Root}

variable {calls : BindGeometry lib ver}

open Parents (Locals readPart)
open Loop.Wiring (front)
open Loop.Wiring.Scratch (splitSteps)
variable {job : IssueArgs}

variable {g : AlgebraArgs} {root : Nat}

variable {make : JobBuilder} {js : JobSite} {middle : Heap}

open NativeRootMessage (Digest)
open HayateRustVerifiers (role)
variable {ids : Fin 4 → Digest} {words : List ProfileWord} {cell : Nat}

variable {coins trials pt cur scs : List Datum} {oracle₀ : PureFn}

open Parents (localPointer)
variable {data : Datum} {aux₀ : Nat}

variable {ops₀ : LeafOperations}
variable {pulled : LeafQuery}

variable {total : List Datum → List Datum → Nat → Option Bool} {matrix : List Datum}
    {reps : List Datum} {rep : Datum} {targets : List Datum}

def selectionErrors := [9,232,251]

set_option maxHeartbeats 64000000 in
theorem selection_errors (ver : Entry) (clean : lib.cleanup = Parents.discard) :
    Rejections lib (algebraFor ver) selectionErrors := by
  apply rejected_region (cleanup := [235,238,241,254,256] ++ leafCleanup) (marks₀ := [])
    clean (algebra_bound ver) (by cases ver <;> rfl)
    (by cases ver <;> decide +kernel) (by cases ver <;> decide +kernel)
  intro _ hit
  contradiction

abbrev SelectClaims := List Datum → List Datum → List Datum → Option (Option (List Datum))

def pickedClaims (reps queries targets : List Datum) :=
  Datum.tuple [.vector reps,.vector [.vector queries],.vector targets]

def selectOutput (reps queries : List Datum) (targets : Option (List Datum)) :=
  leafReply 317 (pickedClaims reps queries) targets

def claimSelection (select : SelectClaims) : PureFn := fun mem xs => do
  let .vector reps ← xs[1]? | none
  let qs ← borrowSlice mem (← xs[2]?)
  let vs ← borrowSlice mem (← xs[3]?)
  return selectOutput reps qs (← select reps qs vs)

structure SelectMethods (lib : Imports S) (i : Nat) (select : SelectClaims) : Prop where
  used : ReadOnlyAt lib i 225 derefVec
  cells : ReadOnlyAt lib i 227 derefVec
  index : ReadOnlyAt lib i 233 vecIndex
  point : ReadOnlyAt lib i 240 derefVec
  sources : ReadOnlyAt lib i 244 derefVec
  claims : ReadOnlyAt lib i 246 (claimSelection select)

variable {chooseClaims : SelectClaims}

theorem SelectMethods.representatives
    (methods : SelectMethods lib (algebraFor ver) chooseClaims)
    (trn : Transition lib (algebraFor ver) 233 mem after) :
    SavedSlots (330::selectionKeep) mem after ∧ ∃ reps, mem (.localSlot 330) = .vector reps := by
  have wire : Wired (algebraFor ver) 233 mem [localPointer 330,.bits 0] (330::selectionKeep) := by
    cases ver <;> exact ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩
  obtain ⟨m,held,kept,idx⟩ := methods.index.apply_wired (d := 348) (fn := 625)
    trn (by cases ver <;> rfl) wire (by decide)
  refine ⟨kept,?_⟩
  simp only [vecIndex,Loop.StdLib.index,localPointer,Addr.load,held.slot_eq List.mem_cons_self] at idx
  cases eq : mem (.localSlot 330) <;> rw [eq] at idx <;> try contradiction
  exact ⟨_,rfl⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
