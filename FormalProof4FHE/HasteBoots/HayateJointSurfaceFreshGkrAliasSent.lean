module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrAliasLoans

@[expose] public section
/-! Transport all three direct alias arguments across the nested Rust frame. -/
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
theorem slice_item_entered
    (copy : Mirror mem after) (read : ptr.load mem = some (.vector rows))
    (hit : rows[j]? = some data) (present : data.present = some data) :
    OuterRead (((migrate push ptr).slice rows.length).element j) (value push data) after := by
  have load : ((ptr.slice rows.length).element j).load mem = some data := by
    simp only [Addr.load,read,Option.bind_eq_bind,Option.bind_some,Datum.elements,le_refl,
      ite_true,List.take_length,hit,present]
  refine ⟨Parents.outer_push ptr,?_⟩
  change (migrate push ((ptr.slice rows.length).element j)).load after = _
  rw [copy.load,load]
  rfl

theorem AliasInput.sent (input : AliasInput g tx ℓ n roots grid mem)
    (loans : AliasLoans g ℓ n roots sources flags mem)
    (call : InnerCall lib 23 228 72 332 mem after x y ev inner) :
    AliasData (migrate push sources) (migrate push usedBuffer)
      (migrate push (lookupField g.proof 3)) n roots grid
      (enter 72 ev.taken ev.request.values) := by
  obtain ⟨_,_,frame⟩ := call.frame
  obtain ⟨m,prep⟩ := call.prepared
  obtain ⟨r,loc⟩ := loans.located
  have saved := prep.saved [3,6,88] rfl
  have live := prep.ops.kept (keep := [333,334]) rfl
  have read : m (.localSlot 338) = endView (lookupField g.proof 3) g.sources :=
    prep.ops.slice (lo := 0) (a := 47209) (b := 11274) (c := 533) (e := 47208) loans.rows rfl rfl
  have first := prep.argument frame.size (n := 0) (d := 333) rfl
  have second := prep.argument frame.size (n := 1) (d := 334) rfl
  have third := prep.argument frame.size (n := 2) (d := 338) rfl
  rw [live.slot_eq (by decide),loans.pool] at first
  rw [live.slot_eq (by decide),loans.mask] at second
  rw [read,endView,input.width] at third
  have copy := mirror 72 ev.taken ev.request.values
  have kept := loans.data.held loc (row_kept saved) (row_kept saved)
  refine ⟨first,⟨flags.length,second,?_⟩,third,?_,?_⟩
  · intro i lt
    have used := loans.used i lt
    have marked : usedBuffer.load ev.taken = some (.vector flags) :=
      factor_load ((saved.slot_eq (by decide)).trans loans.stored)
    exact ⟨(List.getElem?_eq_some_iff.mp used).choose,slice_item_entered copy marked used rfl⟩
  · intro i lt
    obtain ⟨p,c,hit,ptr,stored⟩ := kept.entered copy i lt
    refine ⟨p,c,⟨Parents.outer_push sources,hit⟩,⟨?_,stored⟩⟩
    intro d
    rw [ptr]
    nofun
  intro i lt
  have atRow := slice_item_entered copy (input.rows.saved saved).read (input.table i lt).1 rfl
  rw [(input.table i lt).2,input.width] at atRow
  exact atRow

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
