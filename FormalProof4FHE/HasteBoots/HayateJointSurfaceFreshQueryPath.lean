module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshQueryUnique

@[expose] public section
/-! Certify the single call that dominates the digit test and recover its exact execution segment. -/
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
theorem Occurs.segment (seen : Occurs ps dst p)
    (run : Execution (handler lib fuel depth) lib.cleanup i post y (some 0) origin x ps)
    (cert : uniqueFrom i back = true) (top : i < count)
    (chain : Parents.segment back pcs.reverse dst src = true) :
    ∃ e, Occurs ps src e ∧ Walk lib i pcs e.mem p.mem := by
  rw [←List.reverse_reverse pcs]
  generalize pcs.reverse = blocks at chain ⊢
  induction blocks generalizing dst p with
  | nil =>
    obtain rfl := beq_iff_eq.mp chain
    exact ⟨_,seen,.nil _⟩
  | cons j earlier ih =>
    simp only [Parents.segment,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at chain
    obtain ⟨⟨nz,edge⟩,shorter⟩ := chain
    obtain ⟨e,old,heap,_⟩ := seen.previous run cert top nz edge
    obtain ⟨q,hit,path⟩ := ih old shorter
    rw [List.reverse_cons,←heap]
    exact ⟨q,hit,path.append (.cons (old.move run) (.nil _))⟩

def queryBlock (solo : Bool) := if solo then 92 else 117

def beforeQuery (solo : Bool) : List Nat :=
  if solo then
    [0,2,4,5,8,12,16,20,23,26,28,30,32,34,36,38,41,43,44,46,49,51,54,56,58,60,62,63,64,65,
   66,67,68,69,70,71,72,73,74,75,76,78,80,83,86,89,90]
  else
    [0,2,4,7,11,14,16,18,20,22,24,26,28,30,32,34,36,37,40,44,46,47,49,53,55,57,59,63,66,69,
   70,71,73,77,80,82,84,88,91,93,94,95,96,97,98,99,100,101,102,103,104,106,107,110,112,
   114,119,124,129,133,139,144,149,153,155,157,160,163,167,170,174,179,182,185,189,192,
   195,196,198,199,202,203,205,206,209,210,212,213,216,218,222]

def queryPrefix (solo : Bool) := queryBlock solo :: beforeQuery solo

def keyLookupPC (solo : Bool) := if solo then 175 else 278

set_option maxRecDepth 132000 in
set_option maxHeartbeats 135000000 in
theorem query_path (solo : Bool) :
    onceAt (endpointMethod solo) (queryBlock solo) (beforeQuery solo) = true ∧
    Parents.backwards (endpointMethod solo) (queryPrefix solo).contains = true ∧
    (queryPrefix solo).all (guarded [1,2] (if solo then singleLoans else batchLoans)
      (endpointMethod solo)) = true := by
  cases solo <;> decide +kernel

set_option maxRecDepth 132000 in
set_option maxHeartbeats 120000000 in
theorem digit_dominates_lookup (solo : Bool) :
    cuts (endpointMethod solo) (afterDigits solo) (remainingKey solo).contains = true ∧
    (remainingKey solo).contains (keyLookupPC solo) = true := by
  cases solo <;> decide +kernel

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
