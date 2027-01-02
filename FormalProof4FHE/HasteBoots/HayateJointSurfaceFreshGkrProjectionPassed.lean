module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrProjectionCompare

@[expose] public section
/-! Acceptance forces the comparison to succeed and returns this query’s matrices. -/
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

variable {chooseClaims : SelectClaims}

open Loop.Wiring.Prelude (okValue)
variable {claims : Datum}
variable {cut batch gateCols rawCols : List Datum} {n₁ : Nat} {aggregate : Datum}
variable {proj : ProjectionOps}
theorem ProjectionInput.returned (input : ProjectionInput b k ptr gateCols rawCols mem)
    (methods : ProjectionMethods lib b ops₀ proj)
    (cost : CostContract lib radix)
    (clean : lib.cleanup = Parents.discard)
    (run : AcceptsFrom lib (stackFrame b) post (stackPC b 126) mem)
    (ret : mem (.localSlot (stackReg b 176)) = okValue 367 (.vector pt)) :
    ∃ cut batch pulled, ProjectedAt b k ops₀ proj pt gateCols rawCols cut batch pulled ∧
      post (.localSlot 0) = okValue 207 (.vector pulled.matrices) := by
  have rej := projection_errors b clean
  obtain ⟨cut,batch,pulled,_,split,scalar,live,high,query,resume⟩ :=
    input.issued methods rej run ret
  obtain ⟨_,a,r₁⟩ := rej.edge (k := stackPC b 173) resume (by cases b <;> decide +kernel)
  obtain ⟨_,c,r₂⟩ := rej.edge (k := stackPC b 176) r₁ (by cases b <;> decide +kernel)
  obtain ⟨_,d,r₃⟩ := rej.edge (k := stackPC b 178) r₂ (by cases b <;> decide +kernel)
  obtain ⟨_,e,r₄⟩ := rej.edge (k := stackPC b 180) r₃ (by cases b <;> decide +kernel)
  obtain ⟨k₁,ref,lanes,slots,view⟩ := live.high_view methods a.transition high
  have p₁ := live.kept (k₁.thin (by cases b <;> decide))
  obtain ⟨k₂,point,gates⟩ := p₁.gates_view methods c.transition view
  have p₂ := p₁.kept (k₂.thin (by cases b <;> decide))
  obtain ⟨k₃,tables,values⟩ := p₂.columns_view methods d.transition gates
  have p₃ := p₂.kept (k₃.thin (by cases b <;> decide))
  have args := k₂.trans (k₃.thin (by cases b <;> decide))
  have saved := k₁.trans (args.thin (by cases b <;> decide))
  have issued := (saved.slot_eq List.mem_cons_self).trans query
  obtain ⟨k₄,_,test,ans₀⟩ := p₃.gate_test methods e.transition issued
    ((saved.slot_eq (by cases b <;> decide)).trans high)
    ((args.slot_eq (by cases b <;> decide)).trans ref)
    ((args.slot_eq (by cases b <;> decide)).trans lanes)
    ((args.slot_eq (by cases b <;> decide)).trans slots)
    ((k₃.slot_eq List.mem_cons_self).trans point) tables values
  obtain ⟨rfl,_,k₅,last⟩ := projection_passed rej r₄ ans₀
  exact ⟨cut,batch,pulled,⟨split,scalar,test⟩,projection_return clean cost last
    (((k₄.trans k₅).slot_eq List.mem_cons_self).trans issued)⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
