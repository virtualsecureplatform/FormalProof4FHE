module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshQueryPath

@[expose] public section
/-! Keep the query result, the checked operands and the accepted continuation on the same path. -/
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
set_option maxRecDepth 62000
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
def afterQueryPC (solo : Bool) := if solo then 95 else 122

def queryTransfers (solo : Bool) : List Nat :=
  if solo then [95,97,99,101] else [122,128,131,135]

def queryChecks (solo : Bool) :=
  if solo then 105 :: inputTail true else 141 :: 146 :: inputTail false

structure QueryRoute (lib : Imports S) (solo : Bool) (origin : Heap) (p : Passage S)
    (mem after : Heap) : Prop where
  source : Before lib (endpointMethod solo) (queryBlock solo) origin p.mem
  transferred : Walk lib (endpointMethod solo) (queryTransfers solo) p.after mem
  pre : Before lib (endpointMethod solo) (prepareDigitPC solo) origin mem
  checked : Walk lib (endpointMethod solo) (queryChecks solo) mem after
  accepted : Before lib (endpointMethod solo) (afterDigits solo) origin after

theorem query_route
    (run : Execution (handler lib fuel depth) lib.cleanup (endpointMethod solo) post y
      (some 0) origin x ps)
    (call : Occurs ps (queryBlock solo) p)
    (lookup : Occurs ps (keyLookupPC solo) p') :
    ∃ e after, Occurs ps (prepareDigitPC solo) e ∧ QueryRoute lib solo origin p e.mem after := by
  have top : endpointMethod solo < count := by cases solo <;> decide
  obtain ⟨cuts₀,late⟩ := digit_dominates_lookup solo
  obtain ⟨e,atEnd⟩ := lookup.cross run cuts₀ top (by cases solo <;> rfl) late
  have cert := digit_unique solo
  obtain ⟨input,seen,path⟩ := atEnd.segment (pcs := queryChecks solo) (src := prepareDigitPC solo)
    run cert top (by cases solo <;> rfl)
  obtain ⟨use,first,steps⟩ := seen.segment (pcs := queryTransfers solo) (src := afterQueryPC solo)
    run cert top (by cases solo <;> rfl)
  obtain ⟨early,prior,heap,_⟩ := first.previous (j := queryBlock solo) run cert top
    (by cases solo <;> decide) (by cases solo <;> rfl)
  have match₀ := unique_occurrence (query_path solo).1 top run call prior
  subst early
  rw [←heap] at steps
  exact ⟨_,_,seen,call.prefix_run run,steps,seen.prefix_run run,path,atEnd.prefix_run run⟩

theorem Storage.query_parameters (safe : Storage lib) (start : HasTranscript origin)
    (seen : Before lib (endpointMethod solo) (queryBlock solo) origin mem) :
    Shielded true [1,2] origin mem := by
  obtain ⟨id,initial⟩ := start
  obtain ⟨closed,checked⟩ := (query_path solo).2
  apply seen.induct (F := Shielded true [1,2] origin) closed
    (by cases solo <;> decide) (by cases solo <;> decide) (Shielded.refl _ _ _)
  intro n m m' live prior held tr
  have current := (held.slot List.mem_cons_self).trans initial
  have code := List.all_eq_true.mp checked n (by simpa using live)
  cases solo
  · exact held.trans (safe.guarded_step rfl tr code (batch_loans safe prior.prior current (by decide)))
  exact held.trans (safe.guarded_step rfl tr code (single_loans safe prior.prior current))

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
