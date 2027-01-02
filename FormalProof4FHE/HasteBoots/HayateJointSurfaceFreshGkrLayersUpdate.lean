module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrLayersMove

@[expose] public section
/-! Show that a successful iteration appends exactly its returned challenge vector. -/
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
theorem layer_push
    (args : LayersInput id ptr layers mem)
    (pt : mem (.localSlot 5) = .vector pts')
    (vals₀ : mem (.localSlot 42) = .vector cur')
    (draw : mem (.localSlot 17) = .vector rhos)
    (prev : mem (.localSlot 7) = .vector seen)
    (pos : mem (.localSlot 10) = .bits idx)
    (bound : idx + 1 < 2^64) (calls : LayersMethods machine)
    (ran : Resumes machine 70 post stop (some 28) mem start) :
    ∃ mid m, SameSession start mid [] ∧
      LayersState id ptr layers (idx+1) (seen ++ [.vector rhos]) pts' cur' m ∧
      Resumes machine 70 post stop (some 8) m mid := by
  have wire : Wired 70 28 mem [localPointer 7,.vector rhos] [1,2,4,5,7,10] := by
    rw [←overwrite vals₀,←overwrite draw]
    exact ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩
  have posted : taken 70 28 mem (.localSlot 6) = .vector cur' := by
    rw [←overwrite vals₀,←overwrite draw]; rfl
  obtain ⟨mid,m,q,r,_,after,saved,sent,⟨read,rfl⟩,changed,issued,closed,rfl,tail⟩ :=
    ran.record (d := 43) (fn := 1988) (pc := some 32) calls.push (by decide +kernel)
      (fun _ => rfl) wire
  have current := (saved.slot_eq (by decide)).trans prev
  rw [sent,localPointer,pushSources,Addr.load,current] at read
  have result : (⟨.tuple [],[.update (.arg 0) (.vector (seen ++ [.vector rhos]))]⟩ : Reply) =
      r := Option.some.inj read
  subst r
  have wrote : replace (taken 70 28 mem) (.localSlot 7) (.vector (seen ++ [.vector rhos])) =
      after := Option.some.inj changed
  subst after
  let m₀ := replace (replace (taken 70 28 mem) (.localSlot 7) (.vector (seen ++ [.vector rhos])))
    (.localSlot 43) (.tuple [])
  have held : SavedSlots [1,2,4,5,10] mem m₀ :=
    ((saved.thin (other := [1,2,4,5,10]) (by decide)).write _ (by decide)).write _ (by decide)
  have atIndex := (held.slot_eq (by decide)).trans pos
  obtain ⟨_,⟨keep,next⟩,more⟩ := tail.local_step (pc := some 8)
    (test := fun m => SavedSlots [1,2,4,5,6,7] m₀ m ∧ m (.localSlot 10) = .bits (nextLane idx)) (by
      intro _ _
      change ∃ m, singleStep machine 70 32 m₀ mid _ _ = _ ∧ _
      rw [←overwrite atIndex]
      exact ⟨_,rfl,⟨fun _ => rfl,fun _ => rfl,rfl⟩,rfl⟩)
  rw [next_lane bound] at next
  exact ⟨_,_,⟨issued,closed⟩,⟨args.kept ((held.thin (by decide)).trans (keep.thin (by decide))),
    (keep.slot_eq (by decide)).trans ((held.slot_eq (by decide)).trans pt),
    (keep.slot_eq (by decide)).trans posted,keep.slot_eq (by decide),next⟩,more⟩

theorem LayersState.advance
    (st : LayersState id ptr layers idx seen pts cur mem)
    (val : mem (.localSlot 20) = layerResult pts' cur' rhos)
    (bound : idx + 1 < 2^64) (calls : LayersMethods machine)
    (clean : machine.cleanup = Parents.discard)
    (ran : Resumes machine 70 post stop (some 17) mem start) :
    ∃ mid m, SameSession start mid [] ∧
      LayersState id ptr layers (idx+1) (seen ++ [.vector rhos]) pts' cur' m ∧
      Resumes machine 70 post stop (some 8) m mid := by
  obtain ⟨_,held,a,b,d,tail⟩ := layer_branch val ran
  obtain ⟨_,keep,pt,claims,draw,more⟩ := layer_move a b d clean tail
  have saved := (held.thin (by decide)).trans keep
  exact layer_push (st.toLayersInput.kept (saved.thin (by decide))) pt claims draw
    ((saved.slot_eq (by decide)).trans st.prev) ((saved.slot_eq (by decide)).trans st.current)
    bound calls more

def layersResult (seen pts cur : List Datum) :=
  okValue 769 (.tuple [.vector seen,.vector pts,.vector cur])

theorem LayersState.done
    (st : LayersState id ptr layers idx seen pts cur mem)
    (ran : Resumes lib 70 post y (some 13) mem x) :
    post (.localSlot 0) = layersResult seen pts cur ∧ y = x :=
  ran.returns_value rfl (by rw [←overwrite st.prev,←overwrite st.points,←overwrite st.claims];rfl)

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
