module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrDrawValues

@[expose] public section
/-! Follow the exact denominator predicate and the re-draw on its true branch. -/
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
theorem DrawReady.rejected
    (st : DrawReady tr pw table mem) (sample₀ : mem (.localSlot 18) = drawnCell ns)
    (view : mem (.localSlot 25) = localView 12 table)
    (calls : DrawMethods machine draw)
    (ran : Resumes machine 88 post stop (some 14) mem start) :
    ∃ mid m bit, SameSession start mid [] ∧ DrawReady tr pw table m ∧
      m (.localSlot 18) = drawnCell ns ∧ draw.reject table (drawnCell ns) = some bit ∧
      Resumes machine 88 post stop (some (if bit then 16 else 17)) m mid := by
  have first : front 88 14 mem = lastFront 88 14 0 mem := rfl
  have step₀ := front_step (i := 88) (j := 14) (off := 0)
    (by intro block hit; cases hit; rfl)
    (borrow_run (dst := 24) (a := 51310) (b := 22418) (c := 533) (e := 50941) view)
  have eq := first.trans step₀
  have wire : Wired 88 14 mem [localView 12 table,drawnCell ns] (18::retryKeep) := by
    constructor <;> rw [taken,eq,←overwrite sample₀]
    · rfl
    exact ⟨fun _ => rfl,fun _ => rfl,rfl⟩
  obtain ⟨_,m,_,held,read,same,rfl,rest⟩ :=
    ran.read (d := 23) (fn := 2925) (pc := some 15) calls.rejected (by decide +kernel)
      (fun _ => rfl) wire
  have w := (held.slot_eq (by decide)).trans st.values
  simp only [DrawOperations.checkRow,local_vector_view w,Option.bind_eq_bind,Option.bind_some] at read
  obtain ⟨bit,result,h⟩ := Option.bind_eq_some_iff.mp read
  cases h
  obtain ⟨_,saved,more⟩ := rest.local_step (pc := some (if bit then 16 else 17))
    (test := SavedSlots (18::retryKeep) (taken 88 14 mem)) (by
      intro _ _
      cases bit <;> exact ⟨_,rfl,fun _ => rfl,fun _ => rfl,rfl⟩)
  have kept := held.trans saved
  exact ⟨_,_,_,same,st.kept (kept.thin (by decide)),(kept.slot_eq (by decide)).trans sample₀,
    result,more⟩

theorem DrawReady.check
    (st : DrawReady tr pw table mem) (sample₀ : mem (.localSlot 18) = drawnCell ns)
    (calls : DrawMethods machine draw)
    (ran : Resumes machine 88 post stop (some 13) mem start) :
    ∃ mid m bit, SameSession start mid [] ∧ DrawReady tr pw table m ∧
      m (.localSlot 18) = drawnCell ns ∧ draw.reject table (drawnCell ns) = some bit ∧
      Resumes machine 88 post stop (some (if bit then 16 else 17)) m mid := by
  have wire : Wired 88 13 mem [localPointer 12] (18::retryKeep) :=
    ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩
  obtain ⟨_,_,s₁,k₁,view,tail⟩ :=
    ran.local_view (d := 25) (fn := 509) (pc := some 14) calls.table (by decide +kernel)
      (fun _ => rfl) wire (by decide) (by decide) st.values
  obtain ⟨_,_,_,s₂,next,sample₁,bit,rest⟩ :=
    (st.kept (k₁.thin (by decide))).rejected ((k₁.slot_eq (by decide)).trans sample₀) view calls tail
  exact ⟨_,_,_,s₁.silent s₂,next,sample₁,bit,rest⟩

theorem DrawReady.retry
    (st : DrawReady tr pw table mem) (calls : DrawMethods machine draw)
    (ran : Resumes machine 88 post stop (some 16) mem start) :
    ∃ mid m ns, SameSession start mid (Feedback.coin reciprocal ns) ∧ DrawReady tr pw table m ∧
      m (.localSlot 18) = drawnCell ns ∧ Resumes machine 88 post stop (some 13) m mid := by
  have tx := st.tx
  have wire : Wired 88 16 mem [.pointer tr none,labelArg 41 reciprocal] retryKeep := by
    rw [←overwrite tx]
    exact ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩
  have name : (Addr.root (.localSlot 41)).load (taken 88 16 mem) =
      some (.array (encode reciprocal)) := by rw [←overwrite tx]; rfl
  obtain ⟨_,ns₀,draw₀,tail⟩ := ran.coin (d := 29) (fn := 906) (pc := some 18)
    calls.retry (by decide +kernel) (fun _ => rfl) wire name
  have keep := wire.saved.write (d := 29) (drawnCell ns₀) (by decide)
  obtain ⟨_,⟨held,cell⟩,rest⟩ := tail.local_step (pc := some 13)
    (test := fun m => SavedSlots retryKeep (replace (taken 88 16 mem) (.localSlot 29)
      (drawnCell ns₀)) m ∧ m (.localSlot 18) = drawnCell ns₀) (by
      intro _ _
      exact ⟨_,rfl,⟨fun _ => rfl,fun _ => rfl,rfl⟩,rfl⟩)
  exact ⟨_,_,_,draw₀,st.kept (keep.trans held),cell,rest⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
