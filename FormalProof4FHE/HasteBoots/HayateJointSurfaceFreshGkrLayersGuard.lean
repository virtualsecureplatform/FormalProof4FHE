module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrLayersInit

@[expose] public section
/-! Resolve the layer loop guard and both copies of its index from the source operations. -/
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
theorem LayersState.size_read
    (st : LayersState id ptr layers idx seen pts cur mem)
    (calls : LayersMethods machine)
    (ran : Resumes machine 70 post stop (some 8) mem start) :
    ∃ mid m, SameSession start mid [] ∧ LayersState id ptr layers idx seen pts cur m ∧
      m (.localSlot 12) = .bits idx ∧ m (.localSlot 13) = .bits layers.length ∧
      layers.length < 2^64 ∧ Resumes machine 70 post stop (some 10) m mid := by
  let m := replace (replace (replace (replace (replace mem (.localSlot 11) .vacant)
    (.localSlot 12) .vacant) (.localSlot 12) (.bits idx)) (.localSlot 13) .vacant)
    (.localSlot 14) .vacant
  have h : m (.localSlot 2) = endView ptr layers := st.view
  have first : front 70 8 mem = lastFront 70 8 5 m := by
    unfold m; rw [←overwrite st.current]; rfl
  have step₀ := front_step (i := 70) (j := 8) (off := 5)
    (by intro b hit; cases hit; rfl)
    (borrow_run (dst := 14) (a := 57736) (b := 46997) (c := 533) (e := 57738) h)
  have eq := first.trans step₀
  have wire : Wired 70 8 mem [endView ptr layers] layersKeep := by
    constructor <;> rw [taken,eq]
    · rfl
    exact ⟨fun _ => rfl,fun _ => rfl,rfl⟩
  obtain ⟨_,_,_,live,read,same,rfl,rest⟩ :=
    ran.read (d := 13) (fn := 1983) (pc := some 10) calls.size (by decide +kernel)
      (fun _ => rfl) wire
  simp only [sliceSize,endView] at read
  split at read <;> try contradiction
  cases read
  exact ⟨_,_,same,st.kept (live.write (d := 13) (.bits layers.length) (by decide)),
    by rw [taken,eq]; rfl,root_eq ..,by assumption,rest⟩

theorem LayersState.guard
    (args : LayersState id ptr layers idx seen pts cur mem)
    (index₀ : mem (.localSlot 12) = .bits idx) (length₀ : mem (.localSlot 13) = .bits layers.length)
    (ran : Resumes lib 70 post y (some 10) mem x)
    (le : idx ≤ layers.length) (fit : layers.length < 2^64) :
    ∃ m, LayersState id ptr layers idx seen pts cur m ∧
      Resumes lib 70 post y (some (if idx < layers.length then 12 else 13)) m x := by
  apply ran.local_exit (check := fun m => SavedSlots layersKeep mem m ∧
    m (.localSlot 11) = .bits (Visitor.ltWord idx layers.length)) rfl
  · rw [←overwrite index₀,←overwrite length₀]
    exact ⟨_,rfl,⟨fun _ => rfl,fun _ => rfl,rfl⟩,rfl⟩
  rintro m ⟨keep,bit⟩
  simp only [Visitor.ltWord,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (le.trans_lt fit),
    Nat.mod_eq_of_lt fit] at bit
  suffices ∃ m', runExit lib 70 10 m =
      some (some (if idx < layers.length then 12 else 13),m') ∧ SavedSlots layersKeep m m' by
    obtain ⟨_,hit,save⟩ := this
    exact ⟨_,hit,args.kept (keep.trans save)⟩
  rw [←overwrite bit]
  by_cases lt : idx < layers.length
  · rw [ite_eq_left lt,decide_eq_true lt]
    exact ⟨_,rfl,fun _ => rfl,fun _ => rfl,rfl⟩
  rw [ite_eq_right lt,decide_eq_false lt]
  exact ⟨_,rfl,fun _ => rfl,fun _ => rfl,rfl⟩

theorem LayersState.position
    (st : LayersState id ptr layers idx seen pts cur mem)
    (ran : Resumes lib 70 post y (some 12) mem x) :
    ∃ m, LayersState id ptr layers idx seen pts cur m ∧
      m (.localSlot 21) = allocated id ∧ m (.localSlot 22) = .bits idx ∧
      m (.localSlot 25) = .bits idx ∧ Resumes lib 70 post y (some 14) m x := by
  obtain ⟨m,ops,rest⟩ := ran.bounds (d := 27) (k := 14) ⟨_,_,_,rfl⟩
  have tx : m (.localSlot 21) = allocated id :=
    ops.extract (lo := 6) (len := 1) st.tx (by decide +kernel)
      (by intro _ h; rw [←overwrite h]; rfl)
  have num : m (.localSlot 22) = .bits idx :=
    ops.extract (lo := 8) (len := 1) st.current (by decide +kernel)
      (by intro _ h; rw [←overwrite h]; rfl)
  have pos : m (.localSlot 25) = .bits idx :=
    ops.extract (lo := 12) (len := 1) st.current (by decide +kernel)
      (by intro _ h; rw [←overwrite h]; rfl)
  exact ⟨_,st.kept ((ops.kept (by decide +kernel)).write (d := 27) .vacant (by decide)),
    tx,num,pos,rest⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
