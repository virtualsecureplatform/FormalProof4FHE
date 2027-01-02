module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrCubicGuard

@[expose] public section
/-! Read the Boolean sum from the indexed polynomial in the submitted slice. -/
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
theorem CubicInput.line
    (args : CubicInput tr ptr layer₀ polys mem)
    (row : polys[idx]? = some poly) (actual : poly.present = some poly) :
    (sliceEntry ptr polys idx).load mem = some poly := by
  rw [slice_entry_load args.table.read,row,Option.bind_some,actual]

theorem CubicState.total
    (st : CubicState tr ptr layer₀ polys idx rhos claim mem)
    (pos : mem (.localSlot 13) = .bits idx)
    (row : polys[idx]? = some poly) (actual : poly.present = some poly)
    (calls : CubicMethods machine alg)
    (ran : Resumes machine 89 post stop (some 10) mem start) :
    ∃ mid m sum, SameSession start mid [] ∧ CubicState tr ptr layer₀ polys idx rhos claim m ∧
      m (.localSlot 12) = .pointer (sliceEntry ptr polys idx) none ∧
      m (.localSlot 18) = sexticCell sum ∧ alg.total poly = some sum ∧
      Resumes machine 89 post stop (some 11) m mid := by
  have first : front 89 10 mem = lastFront 89 10 0 mem := rfl
  have step₀ := front_step (i := 89) (j := 10) (off := 0)
    (by intro b hit; cases hit; rfl)
    (entry_borrow (dst := 12) (srcTy := 73197) (sliceTy := 67006) (elemTy := 43757)
      (md := 603) (dstTy := 73201) st.view pos)
  have eq := first.trans step₀
  have wire : Wired 89 10 mem [.pointer (sliceEntry ptr polys idx) none] cubicKeep := by
    constructor <;> rw [taken,eq]
    · rfl
    exact ⟨fun _ => rfl,fun _ => rfl,rfl⟩
  obtain ⟨_,_,_,saved,seen,same,rfl,tail⟩ :=
    ran.read (d := 18) (fn := 2929) (pc := some 11) calls.total (by decide +kernel)
      (fun _ => rfl) wire
  have read := (st.kept saved).toCubicInput.line row actual
  simp only [CubicOperations.sum,inspectShared,borrowOne,read,Option.bind_eq_bind,
    Option.bind_some] at seen
  obtain ⟨sum,checked,rfl⟩ := Option.map_eq_some_iff.mp seen
  exact ⟨_,_,_,same,st.kept (saved.write (d := 18) (sexticCell sum) (by decide)),
    by rw [taken,eq]; rfl,root_eq ..,checked,tail⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
