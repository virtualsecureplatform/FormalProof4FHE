module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrAliasBound

@[expose] public section
/-! Read the mask from the actual canonical request and virtual linear form slices. -/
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
open HayateRustUllbcHeap (Address)
variable {sources maskPtr cells : Addr} {roots : Nat → Digest} {grid : Nat → List Datum}
    {retained : List Nat} {key₀ : Digest}
variable {ops₁ : AliasOps} {early : Nat} {idx₀ : Option Nat} {before₀ : Heap}
open Loop.StdLib (iterator)

open HayateRustUllbcMirror (Mirror)
variable {flags : List Datum} {selector : PureFn}
    {mark : Nat → List Datum → List Datum → Option (List Datum)}
abbrev MarkSlots := Nat → List Datum → List Datum → Option (List Datum)

def markSources (mark : MarkSlots) : PureFn := fun m args => do
  let .bits size ← args[0]? | none
  let requests ← borrowSlice m (← args[1]?)
  let forms ← borrowSlice m (← args[2]?)
  return .vector (← mark size requests forms)

def MarksAll (mark : MarkSlots) (n : Nat) (requests forms : List Datum) :=
  ∀ size bits, mark size requests forms = some bits →
    ∀ i < n, bits[i]? = some (.bits 1)

theorem AlgebraRequests.marked (st : AlgebraRequests g mem)
    (forms : FullRequests 5 rows mem)
    (marker : ReadOnlyAt lib 23 45 (markSources mark))
    (all : MarksAll mark n g.rows rows)
    (step : Transition lib 23 45 mem after) : MarkedAt n after := by
  obtain ⟨p,ref,read⟩ := forms.vector
  obtain ⟨m,e,call⟩ := pure_step (d := 88) (fn := 1341) step marker rfl
  have requests : m (.localSlot 91) = endView algebraRequests g.rows :=
    call.ops.slice (lo := 2) (a := 46663) (b := 19642) (c := 533) (e := 46813) st.view rfl rfl
  have terms : m (.localSlot 92) = endView p rows :=
    call.ops.slice (lo := 4) (a := 29058) (b := 19653) (c := 533) (e := 46814) ref rfl rfl
  have a := (call.moved 1 91 rfl).trans (congrArg some requests)
  have b := (call.moved 2 92 rfl).trans (congrArg some terms)
  have held := call.saved [8] rfl
  have first : borrowSlice e.taken (endView algebraRequests g.rows) = some g.rows :=
    local_slice ((held.slot_eq List.mem_cons_self).trans st.rows)
  have second : borrowSlice e.taken (endView p rows) = some rows := vector_view (read.saved held).read
  have result := call.answer
  simp only [markSources,a,b,first,second,Option.bind_eq_bind,Option.bind_some] at result
  obtain ⟨_,_,result⟩ := Option.bind_eq_some_iff.mp result
  split at result <;> try contradiction
  obtain ⟨out,marked,eq⟩ := Option.bind_eq_some_iff.mp result
  exact ⟨out,call.stored.trans (Option.some.inj eq).symm,all _ _ marked⟩

theorem AlgebraEntry.marked_at (st : AlgebraEntry g ℓ tx origin)
    (forms : SharedForms tx rows origin) (safe : RowStorage lib) (extra : SharedRows lib)
    (reader : ReadOnlyAt lib 23 22 derefVec) (marker : ReadOnlyAt lib 23 45 (markSources mark))
    (requests : ∀ m, Before lib 23 22 origin m → m (.localSlot 8) = .vector g.rows)
    (all : MarksAll mark n g.rows rows) (prior : Before lib 23 45 origin mem)
    (step : Transition lib 23 45 mem after) : MarkedAt n after := by
  have ready := st.requests (ver := .direct16) safe reader requests prior (.inl (by decide))
  obtain ⟨r,free,base₀⟩ := forms.apart
  have save := st.shared (ver := .direct16) safe extra (by decide) (by decide)
    base₀ free prior (.inl (by decide))
  exact ready.marked (forms.held base₀ free save (by decide)).read marker all step

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
