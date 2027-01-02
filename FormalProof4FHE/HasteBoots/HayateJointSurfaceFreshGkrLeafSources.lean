module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrLeafProjection

@[expose] public section
/-! Match the scalar query, lane count and submitted source matrix at project_terminal. -/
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

theorem LeafInput.source_view (input : LeafInput g rows coins trials pt cur mem)
    (methods : LeafMethods lib (algebraFor ver) ops₀)
    (trn : Transition lib (algebraFor ver) 182 mem after) :
    SavedSlots (268::leafKeep) mem after ∧
      after (.localSlot 290) = localPointer 268 ∧ after (.localSlot 292) = .bits 8 ∧
      after (.localSlot 294) = endView (lookupField g.proof 3) g.sources := by
  obtain ⟨m,_,call⟩ := pure_step (d := 294) (fn := 178) trn methods.values
    (by cases ver <;> rfl)
  have pointer : m (.localSlot 290) = localPointer 268 :=
    call.ops.set (idx := 10) (len := 2) (by cases ver <;> rfl) (by intro; cases ver <;> rfl)
  have lanes : m (.localSlot 292) = .bits 8 := by
    apply call.ops.extract (lo := 13) (len := 1) input.width (by cases ver <;> rfl)
    intro _ live
    rw [←overwrite live]
    cases ver <;> rfl
  have ref : m (.localSlot 295) = .pointer (lookupField g.proof 3) none := by
    apply call.ops.extract (lo := 18) (len := 2) input.ready.proof (by cases ver <;> rfl)
    intro _ live
    rw [←overwrite live]
    cases ver <;> rfl
  have saved := call.after_locals (keep := [290,292]) (by cases ver <;> rfl) (by decide)
  have sent := (call.moved 0 295 (by cases ver <;> rfl)).trans (congrArg some ref)
  exact ⟨call.kept (by cases ver <;> rfl) (by decide),
    (saved.slot_eq (by decide)).trans pointer,(saved.slot_eq (by decide)).trans lanes,
    call.outer_view sent input.ready.sources (by cases ver <;> rfl)⟩

theorem LeafInput.project_result (input : LeafInput g rows coins trials pt cur mem)
    (methods : LeafMethods lib (algebraFor ver) ops₀)
    (trn : Transition lib (algebraFor ver) 190 mem after)
    (stored : mem (.localSlot 268) = pulled.encode)
    (ref : mem (.localSlot 290) = localPointer 268)
    (lanes : mem (.localSlot 292) = .bits 8)
    (view : mem (.localSlot 294) = endView (lookupField g.proof 3) g.sources) :
    SavedSlots (268::leafKeep) mem after ∧ ∃ result,
      ops₀.project pulled.encode g.sources = some result ∧
      after (.localSlot 289) = leafReply 784 Datum.vector result := by
  obtain ⟨m,e,call⟩ := pure_step (d := 289) (fn := 1372) trn methods.sources
    (by cases ver <;> rfl)
  have args := call.ops.kept (keep := [290,292]) (by cases ver <;> rfl)
  have sources : m (.localSlot 293) = endView (lookupField g.proof 3) g.sources :=
    call.ops.slice (lo := 0) (a := 47159) (b := 11274) (c := 533) (e := 47158)
      view (by cases ver <;> rfl) (by cases ver <;> rfl)
  have kept := call.saved (268::leafKeep) (by cases ver <;> rfl)
  have a := (call.moved 0 290 (by cases ver <;> rfl)).trans
    (congrArg some ((args.slot_eq (by decide)).trans ref))
  have b := (call.moved 1 292 (by cases ver <;> rfl)).trans
    (congrArg some ((args.slot_eq (by decide)).trans lanes))
  have c := (call.moved 2 293 (by cases ver <;> rfl)).trans (congrArg some sources)
  have query : borrowOne e.taken (localPointer 268) = some pulled.encode := by
    rw [localPointer,borrowOne,Addr.load,(kept.slot_eq (by decide)).trans stored]
    rfl
  have read : borrowSlice e.taken (endView (lookupField g.proof 3) g.sources) = some g.sources :=
    vector_view (input.ready.sources.saved kept).read
  have result := call.answer
  simp only [LeafOperations.sources,a,b,c,Option.bind_eq_bind,Option.bind_some,query,read] at result
  obtain ⟨out,ran,eq⟩ := Option.bind_eq_some_iff.mp result
  exact ⟨call.kept (by cases ver <;> rfl) (by decide),out,ran,
    call.stored.trans (Option.some.inj eq).symm⟩

theorem LeafInput.project (input : LeafInput g rows coins trials pt cur mem)
    (methods : LeafMethods lib (algebraFor ver) ops₀)
    (rej : Rejections lib (algebraFor ver) leafErrors)
    (run : AcceptsFrom lib (algebraFor ver) post 182 mem)
    (stored : mem (.localSlot 268) = pulled.encode) :
    ∃ result m, ops₀.project pulled.encode g.sources = some (some result) ∧
      SavedSlots (268::leafKeep) mem m ∧ m (.localSlot 286) = .vector result ∧
      AcceptsFrom lib (algebraFor ver) post 207 m := by
  obtain ⟨_,a,r₁⟩ := rej.edge (k := 190) run (by cases ver <;> decide +kernel)
  obtain ⟨_,b,r₂⟩ := rej.edge (k := 195) r₁ (by cases ver <;> decide +kernel)
  obtain ⟨s₁,p,w,v⟩ := input.source_view methods a.transition
  have alive := (s₁.slot_eq (by decide)).trans stored
  obtain ⟨s₂,r,project,eq⟩ := (input.kept (s₁.thin (by decide))).project_result
    methods b.transition alive p w v
  obtain ⟨out,m,rfl,save,q,tail⟩ := leaf_projection_accepted rej r₂ eq
  exact ⟨out,m,project,s₁.trans (s₂.trans save),q,tail⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
