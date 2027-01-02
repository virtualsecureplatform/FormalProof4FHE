module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrDrawHash

@[expose] public section
/-! Show that tuple evaluation reads the supplied table and prepares the first reciprocal draw. -/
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
open NativeRootMessage (Digest)
open Parents (Locals readPart ambient)

open HayateRustUllbcStore (away root_eq)
open HayateRustUllbcHashState (message)
open HayateRustUllbcRelocate (map_eq)
open NativeTranscript (utf8)
variable {pp₀ : Addr} {c₀ arg : Datum} {bytes : Bytes} {top : List Datum}
open Parents (localPointer)
variable {tr₀ : Addr} {pts cur : List Datum}
variable {tree : TreeOperations}
open HayateLeaves (Sextic)
open Loop.Wiring (front)
variable {layer₀ : Nat} {polys rhos : List Datum} {claim update : Sextic} {poly : Datum}
    {addr₀ : Addr} {flag : Bool} {r₀ : List Datum}
variable {alg : CubicOperations}
open HayateRustUllbcEffects (base)
open HayateRustUllbcEval (tagOrBits)
variable {proof : Addr} {pairs weights : List Datum} {p₀ v₀ : Addr}
    {weight expected result₀ : Sextic} {qs : List Datum} {sum₀ : Sextic} {ns₀ : List Nat}
variable {cub : CubicOperations} {layer : LayerOperations}
variable {la : LayerArgs}
variable {read₀ : CubicRead}
variable {apply₀ : List Datum → List Datum → Option Sextic} {out eq₀ prod : Sextic}
variable {layers seen pts' cur' : List Datum}
variable {pw table : List Datum} {ns' : List Nat}
open Erasure (Base instrument)
variable {draw : DrawOperations}
def retryKeep := [1,9,12]

structure DrawReady (tr : Addr) (pw table : List Datum) (m : Heap) : Prop where
  tx : m (.localSlot 1) = .pointer tr none
  weights : m (.localSlot 9) = .vector pw
  values : m (.localSlot 12) = .vector table

theorem DrawReady.kept (st : DrawReady tr pw table mem) (held : SavedSlots retryKeep mem after) :
    DrawReady tr pw table after :=
  ⟨(held.slot_eq (by decide)).trans st.tx,(held.slot_eq (by decide)).trans st.weights,
    (held.slot_eq (by decide)).trans st.values⟩

theorem DrawInput.values
    (st : DrawInput tr ptr n rows mem) (weights₀ : mem (.localSlot 9) = .vector pw)
    (src : mem (.localSlot 13) = endView ptr rows)
    (view : mem (.localSlot 15) = localView 9 pw)
    (calls : DrawMethods machine draw)
    (ran : Resumes machine 88 post stop (some 6) mem start) :
    ∃ mid m table, SameSession start mid [] ∧ DrawReady tr pw table m ∧
      draw.values rows pw = some table ∧ Resumes machine 88 post stop (some 9) m mid := by
  have first : front 88 6 mem = lastFront 88 6 0 mem := rfl
  have step₀ := front_step (i := 88) (j := 6) (off := 0)
    (by intro block hit; cases hit; rfl)
    (borrow_run (dst := 14) (a := 50932) (b := 22418) (c := 533) (e := 41146) view)
  have eq := first.trans step₀
  have wire : Wired 88 6 mem [endView ptr rows,localView 9 pw] (9::drawKeep) := by
    constructor <;> rw [taken,eq,←overwrite src]
    · rfl
    exact ⟨fun _ => rfl,fun _ => rfl,rfl⟩
  obtain ⟨_,_,_,held,read,same,rfl,rest⟩ :=
    ran.read (d := 12) (fn := 2924) (pc := some 9) calls.values (by decide +kernel)
      (fun _ => rfl) wire
  have table₀ := (st.table.saved held).read
  have w := (held.slot_eq (by decide)).trans weights₀
  have a : borrowSlice (taken 88 6 mem) (endView ptr rows) = some rows := vector_view table₀
  simp only [DrawOperations.compress,a,local_vector_view w,Option.bind_eq_bind,Option.bind_some] at read
  obtain ⟨ys,result,h⟩ := Option.bind_eq_some_iff.mp read
  cases h
  have save := held.write (d := 12) (.vector ys) (by decide)
  exact ⟨_,_,_,same,⟨(save.slot_eq (by decide)).trans st.tx,
    (save.slot_eq (by decide)).trans weights₀,root_eq ..⟩,result,rest⟩

theorem DrawReady.sample
    (st : DrawReady tr pw table mem) (calls : DrawMethods machine draw)
    (ran : Resumes machine 88 post stop (some 9) mem start) :
    ∃ mid m ns, SameSession start mid (Feedback.coin reciprocal ns) ∧ DrawReady tr pw table m ∧
      m (.localSlot 18) = drawnCell ns ∧ Resumes machine 88 post stop (some 13) m mid := by
  have tx := st.tx
  have wire : Wired 88 9 mem [.pointer tr none,labelArg 39 reciprocal] retryKeep := by
    rw [←overwrite tx]
    exact ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩
  have name : (Addr.root (.localSlot 39)).load (taken 88 9 mem) =
      some (.array (encode reciprocal)) := by rw [←overwrite tx]; rfl
  obtain ⟨_,ns₀,draw₀,tail⟩ := ran.coin (d := 18) (fn := 906) (pc := some 11)
    calls.sample (by decide +kernel) (fun _ => rfl) wire name
  have keep := wire.saved.write (d := 18) (drawnCell ns₀) (by decide)
  obtain ⟨_,⟨held,cell⟩,rest⟩ := tail.local_step (pc := some 13)
    (test := fun m => SavedSlots retryKeep (replace (taken 88 9 mem) (.localSlot 18)
      (drawnCell ns₀)) m ∧ m (.localSlot 18) = drawnCell ns₀) (by
      intro _ _
      exact ⟨_,rfl,⟨fun _ => rfl,fun _ => rfl,rfl⟩,rfl⟩)
  exact ⟨_,_,_,draw₀,st.kept (keep.trans held),cell,rest⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
