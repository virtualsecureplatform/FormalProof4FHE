module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrLayers

@[expose] public section
/-! Unpack the initial point and claims before allocating the history vector. -/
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
def layersSeed (pts cur : List Datum) := Datum.tuple [.vector pts,.vector cur]

theorem LayersInput.width_read
    (args : LayersInput id ptr layers mem)
    (seed : mem (.localSlot 3) = layersSeed pts cur)
    (calls : LayersMethods machine)
    (ran : Resumes machine 70 post stop (some 0) mem start) :
    ∃ mid m, SameSession start mid [] ∧ LayersInput id ptr layers m ∧
      m (.localSlot 5) = .vector pts ∧ m (.localSlot 6) = .vector cur ∧
      m (.localSlot 8) = .bits layers.length ∧ Resumes machine 70 post stop (some 2) m mid := by
  let m := (localSteps ((((source 70 0).map (·.body)).getD []).take 20) mem).getD mem
  have h : m (.localSlot 2) = endView ptr layers := by
    unfold m
    rw [←overwrite seed]
    exact args.view
  have first : front 70 0 mem = lastFront 70 0 20 m := by
    unfold m
    rw [←overwrite seed]
    rfl
  have step₀ := front_step (i := 70) (j := 0) (off := 20)
    (by intro b hit; cases hit; rfl)
    (borrow_run (dst := 9) (a := 57736) (b := 46997) (c := 533) (e := 57737) h)
  have eq := first.trans step₀
  have sent : Wired 70 0 mem [endView ptr layers] [1,2,4] ∧
      taken 70 0 mem (.localSlot 5) = .vector pts ∧
      taken 70 0 mem (.localSlot 6) = .vector cur := by
    refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> rw [taken,eq] <;> unfold m <;> rw [←overwrite seed]
    · rfl
    · exact ⟨fun _ => rfl,fun _ => rfl,rfl⟩
    · rfl
    rfl
  obtain ⟨wire,a,b⟩ := sent
  obtain ⟨_,_,_,live,read,same,rfl,rest⟩ :=
    ran.read (d := 8) (fn := 1983) (pc := some 2) calls.width (by decide +kernel)
      (fun _ => rfl) wire
  simp only [sliceSize,endView] at read
  split at read <;> try contradiction
  cases read
  exact ⟨_,_,same,args.kept (live.write (d := 8) (.bits layers.length) (by decide)),
    a,b,root_eq ..,rest⟩

theorem LayersInput.initialize
    (args : LayersInput id ptr layers mem)
    (seed : mem (.localSlot 3) = layersSeed pts cur)
    (calls : LayersMethods machine)
    (ran : Resumes machine 70 post stop (some 0) mem start) :
    ∃ mid m, SameSession start mid [] ∧ LayersState id ptr layers 0 [] pts cur m ∧
      Resumes machine 70 post stop (some 8) m mid := by
  obtain ⟨_,after,s₁,st,a,b,len,tail⟩ := args.width_read seed calls ran
  have wire : Wired 70 2 after [.bits layers.length] [1,2,4,5,6] := by
    rw [←overwrite len]
    exact ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩
  obtain ⟨_,m,v,held,read,s₂,_,rest⟩ :=
    tail.read (d := 7) (fn := 1984) (pc := some 5) calls.allocate (by decide +kernel)
      (fun _ => rfl) wire
  have eq : Datum.vector [] = v := Option.some.inj read
  subst v
  obtain ⟨_,⟨saved,pos⟩,out⟩ := rest.local_step (pc := some 8)
    (test := fun after => SavedSlots [1,2,4,5,6,7] (replace m (.localSlot 7) (.vector [])) after ∧
      after (.localSlot 10) = .bits 0) (by
      intro _ _
      exact ⟨_,rfl,⟨fun _ => rfl,fun _ => rfl,rfl⟩,rfl⟩)
  have keep := (held.write (d := 7) (.vector []) (by decide)).trans (saved.thin (by decide))
  exact ⟨_,_,s₁.silent s₂,⟨st.kept (keep.thin (by decide)),(keep.slot_eq (by decide)).trans a,
    (keep.slot_eq (by decide)).trans b,saved.slot_eq (by decide),pos⟩,out⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
