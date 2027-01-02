module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrRoleKeep

@[expose] public section
/-! Trace the parameter reborrow through the request and form slice conversions. -/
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

def JobSite.helper (js : JobSite) := if js.stacked then 3 else 4
def JobSite.loan (js : JobSite) := js.row + (if js.stacked then 17 else 16)
def JobSite.late (js : JobSite) :=
  if js.stacked then [js.formsPC] else [js.borrowPC,js.formsPC]

theorem JobMethods.late_guard (methods : JobMethods lib make js)
    (inside : j ∈ js.late) : ImportAt lib js.outer j false [js.helper,js.loan] := by
  have options : j = js.borrowPC ∨ j = js.formsPC := by
    unfold JobSite.late at inside
    split at inside <;> simp_all
  rcases options with rfl | rfl
  · exact methods.rows.imports
  exact methods.forms.imports

theorem JobMethods.start_guard (methods : JobMethods lib make js) :
    ImportAt lib js.outer js.views false [js.helper,js.loan] := by
  cases js
  · exact (methods.sources rfl).imports
  · exact (methods.sources rfl).imports
  · exact methods.rows.imports
  exact methods.rows.imports

theorem JobMethods.helper_loan (methods : JobMethods lib make js)
    (clean : lib.cleanup = Parents.discard)
    (prior : Before lib js.outer js.handoff origin mem)
    (arg : mem (.localSlot js.helper) = .pointer ptr none)
    (ops : Locals js.outer js.handoff mem after) :
    after (.localSlot js.loan) = .pointer ptr none := by
  obtain ⟨_,_,walk⟩ := prior.segment (srcPC := js.views) (pcs := js.views::js.late)
    js.path_ok.1 js.path_ok.2.1 (by cases js <;> decide)
  obtain ⟨_,first,rest⟩ := walk.uncons
  have saved := stable_walk (keep := [js.helper,js.loan]) rest clean
    (fun _ h => methods.late_guard h) (by cases js <;> rfl)
  obtain ⟨m,code,held⟩ := methods.start_guard.exit clean first (by cases js <;> rfl)
  have before := code.kept (keep := [js.helper]) (by cases js <;> rfl)
  have ref := (before.slot_eq List.mem_cons_self).symm.trans
    (((held.trans saved).slot_eq List.mem_cons_self).symm.trans arg)
  rw [(ops.kept (keep := [js.loan]) (by cases js <;> rfl)).slot_eq List.mem_cons_self,
    (held.trans saved).slot_eq (List.mem_cons_of_mem _ List.mem_cons_self)]
  apply code.extract (lo := if js.stacked then 10 else 9) (len := 1) ref (by cases js <;> rfl)
  intro _ yes
  rw [←overwrite yes]
  cases js <;> rfl

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
