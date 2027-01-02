module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrProjectionParts

@[expose] public section
/-! Join the split and scalar methods to the same accepted suffix, retaining the per-gate input slice. -/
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
theorem ProjectionInput.issued (input : ProjectionInput b k ptr gateCols rawCols mem)
    (methods : ProjectionMethods lib b ops₀ proj)
    (rej : Rejections lib (stackFrame b) (projectionErrors b))
    (run : AcceptsFrom lib (stackFrame b) post (stackPC b 126) mem)
    (ret : mem (.localSlot (stackReg b 176)) = okValue 367 (.vector pt)) :
    ∃ cut batch pulled m,
      proj.split pt (splitBase b) (Nat.clog 2 k) = some (cut,batch) ∧
      ops₀.scalar (baseDepth b .batch) cut = some (some pulled) ∧
      ProjectionInput b k ptr gateCols rawCols m ∧
      m (.localSlot (stackReg b 196)) = .vector batch ∧
      m (.localSlot (stackReg b 204)) = pulled.encode ∧
      AcceptsFrom lib (stackFrame b) post (stackPC b 169) m := by
  obtain ⟨_,keep,point,resume⟩ := projected_point rej run ret
  obtain ⟨_,e₁,r₁⟩ := rej.edge (k := stackPC b 144) resume (by cases b <;> decide +kernel)
  obtain ⟨_,e₂,r₂⟩ := rej.edge (k := stackPC b 148) r₁ (by cases b <;> decide +kernel)
  obtain ⟨_,e₃,r₃⟩ := rej.edge (k := stackPC b 152) r₂ (by cases b <;> decide +kernel)
  obtain ⟨_,e₄,r₄⟩ := rej.edge (k := stackPC b 158) r₃ (by cases b <;> decide +kernel)
  obtain ⟨k₁,view⟩ := methods.point_view e₁.transition point
  have p₁ := input.kept (keep.trans (k₁.thin (by cases b <;> decide)))
  obtain ⟨k₂,cut,batch,split,done⟩ := p₁.partition methods e₂.transition
    ((k₁.slot_eq List.mem_cons_self).trans point) view
  obtain ⟨k₃,low,high,depth,width,slice⟩ := (p₁.kept k₂).parts methods e₃.transition done
  obtain ⟨k₄,out,scalar,answer⟩ := methods.query e₄.transition low depth width slice
  obtain ⟨pulled,m,rfl,k₅,query,last⟩ := projected_scalar_accepted rej r₄ answer
  have saved := k₄.trans k₅
  exact ⟨cut,batch,pulled,m,split,scalar,
    p₁.kept (k₂.trans (k₃.trans (saved.thin (by cases b <;> decide)))),
    (saved.slot_eq List.mem_cons_self).trans high,query,last⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
