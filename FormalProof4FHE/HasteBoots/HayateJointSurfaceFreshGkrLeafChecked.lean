module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrLeafCompare

@[expose] public section
/-! Every accepted algebra execution reaches the true terminal guard with the same projected rows. -/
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

theorem leaf_required (edge : OnEdge lib (algebraFor ver) 220 221 mem after)
    (result : mem (.localSlot 301) = .bits b.toNat) :
    b = true ∧ SavedSlots compareKeep mem after := by
  constructor
  · cases b
    · have bad : 221 = 222 := by
        apply edge_fixed_next edge
        intro _ _ _
        rw [←overwrite result]
        cases ver <;> exact ⟨_,rfl⟩
      contradiction
    rfl
  apply fixed_step (test := SavedSlots compareKeep mem) edge.transition
  intro _ _ _
  rw [←overwrite result]
  cases ver <;> cases b <;> exact ⟨_,_,rfl,fun _ => rfl,fun _ => rfl,rfl⟩

theorem LeafInput.finish (input : LeafInput g rows coins trials pt cur mem)
    (methods : LeafMethods lib (algebraFor ver) ops₀)
    (rej : Rejections lib (algebraFor ver) leafErrors)
    (run : AcceptsFrom lib (algebraFor ver) post 207 mem)
    (out : mem (.localSlot 286) = .vector scs) :
    ops₀.terminal g.rows rows coins cur scs = some true ∧
      ∃ m, SavedSlots compareKeep mem m ∧ AcceptsFrom lib (algebraFor ver) post 221 m := by
  obtain ⟨_,path,r₁⟩ := rej.walk (pcs := [207,213,217]) (dst := 219) run
    (by cases ver <;> decide +kernel)
  obtain ⟨_,call,r₂⟩ := rej.edge (k := 220) r₁ (by cases ver <;> decide +kernel)
  obtain ⟨_,check,r₃⟩ := rej.edge (k := 221) r₂ (by cases ver <;> decide +kernel)
  obtain ⟨s₁,ready⟩ := input.prepare methods path out
  obtain ⟨s₂,flag,term,ret⟩ := ready.terminal methods call.transition
  obtain ⟨rfl,s₃⟩ := leaf_required check ret
  exact ⟨term,_,s₁.trans (s₂.trans s₃),r₃⟩

structure LeafChecked (ops₀ : LeafOperations) (g : AlgebraArgs) (rows coins pt cur : List Datum)
    (pull : LeafQuery) : Prop where
  scalar : ∃ n, ops₀.scalar n pt = some (some pull)
  projected : ∃ scs, ops₀.project pull.encode g.sources = some (some scs) ∧
    ops₀.terminal g.rows rows coins cur scs = some true

theorem leaf_checked
    (run : Execution (handler lib fuel depth) lib.cleanup (algebraFor ver) post y
      (some 0) origin x ps)
    (ok : passed (algebraFor ver) post) (seen : Occurs ps 114 p)
    (clean : lib.cleanup = Parents.discard) (safe : LeafGuard lib ver)
    (methods : LeafMethods lib (algebraFor ver) ops₀)
    (ready : AlgebraReady g p.after)
    (table : FullRequests 5 rows p.after)
    (width : p.after (.localSlot 75) = .bits 8)
    (tickets : p.after (.localSlot 128) = .vector coins)
    (answer : p.after (.localSlot 155) = layersResult trials pt cur) :
    ∃ pull m, LeafChecked ops₀ g rows coins pt cur pull ∧
      SavedSlots (128::algebraKeep) p.after m ∧ LeafInput g rows coins trials pt cur m ∧
      m (.localSlot 268) = pull.encode ∧ AcceptsFrom lib (algebraFor ver) post 221 m := by
  have rej := leaf_errors ver clean
  obtain ⟨_,held,start,r₁⟩ := leaf_input run ok seen clean safe ready table width tickets answer
  obtain ⟨n,pull,_,scalar,s₁,query,r₂⟩ := start.query methods rej r₁
  have inputs := start.kept s₁
  obtain ⟨out,_,projection,s₂,projected,r₃⟩ := inputs.project methods rej r₂ query
  obtain ⟨check,_,s₃,r₄⟩ := (inputs.kept (s₂.thin (by decide))).finish methods rej r₃ projected
  have save := s₂.trans (s₃.thin (by decide))
  have kept := s₁.trans (save.thin (by decide))
  exact ⟨pull,_,⟨⟨n,scalar⟩,out,projection,check⟩,held.trans (kept.thin (by decide)),
    start.kept kept,(save.slot_eq (by decide)).trans query,r₄⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
