module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrCubicState

@[expose] public section
/-! Check the loop guard and the index used in the slice bounds check. -/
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
theorem CubicState.size_read
    (st : CubicState tr ptr layer₀ polys idx rhos claim mem)
    (calls : CubicMethods machine alg)
    (ran : Resumes machine 89 post stop (some 3) mem start) :
    ∃ mid m, SameSession start mid [] ∧ CubicState tr ptr layer₀ polys idx rhos claim m ∧
      m (.localSlot 9) = .bits idx ∧ m (.localSlot 10) = .bits polys.length ∧
      polys.length < 2^64 ∧ Resumes machine 89 post stop (some 5) m mid := by
  let m := replace (replace (replace (replace (replace mem (.localSlot 8) .vacant)
    (.localSlot 9) .vacant) (.localSlot 9) (.bits idx)) (.localSlot 10) .vacant)
    (.localSlot 11) .vacant
  have h : m (.localSlot 3) = endView ptr polys := st.view
  have first : front 89 3 mem = lastFront 89 3 5 m := by
    unfold m; rw [←overwrite st.current]; rfl
  have step₀ := front_step (i := 89) (j := 3) (off := 5)
    (by intro b hit; cases hit; rfl)
    (borrow_run (dst := 11) (a := 73197) (b := 67006) (c := 533) (e := 73198) h)
  have eq := first.trans step₀
  have wire : Wired 89 3 mem [endView ptr polys] cubicKeep := by
    constructor <;> rw [taken,eq]
    · rfl
    exact ⟨fun _ => rfl,fun _ => rfl,rfl⟩
  obtain ⟨_,_,_,live,read,same,rfl,rest⟩ :=
    ran.read (d := 10) (fn := 2928) (pc := some 5) calls.size (by decide +kernel)
      (fun _ => rfl) wire
  simp only [sliceSize,endView] at read
  split at read <;> try contradiction
  cases read
  exact ⟨_,_,same,st.kept (live.write (d := 10) (.bits polys.length) (by decide)),
    by rw [taken,eq]; rfl,root_eq ..,by assumption,rest⟩

theorem CubicState.guard
    (args : CubicState tr ptr layer₀ polys idx rhos claim mem)
    (index₀ : mem (.localSlot 9) = .bits idx) (length₀ : mem (.localSlot 10) = .bits polys.length)
    (ran : Resumes lib 89 post y (some 5) mem x)
    (le : idx ≤ polys.length) (fit : polys.length < 2^64) :
    ∃ m, CubicState tr ptr layer₀ polys idx rhos claim m ∧
      Resumes lib 89 post y (some (if idx < polys.length then 8 else 9)) m x := by
  apply ran.local_exit (check := fun m => SavedSlots cubicKeep mem m ∧
    m (.localSlot 8) = .bits (Visitor.ltWord idx polys.length)) rfl
  · rw [←overwrite index₀,←overwrite length₀]
    exact ⟨_,rfl,⟨fun _ => rfl,fun _ => rfl,rfl⟩,rfl⟩
  rintro m ⟨keep,bit⟩
  simp only [Visitor.ltWord,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (le.trans_lt fit),
    Nat.mod_eq_of_lt fit] at bit
  suffices ∃ m', runExit lib 89 5 m =
      some (some (if idx < polys.length then 8 else 9),m') ∧ SavedSlots cubicKeep m m' by
    obtain ⟨_,hit,save⟩ := this
    exact ⟨_,hit,args.kept (keep.trans save)⟩
  rw [←overwrite bit]
  by_cases lt : idx < polys.length
  · rw [ite_eq_left lt,decide_eq_true lt]
    exact ⟨_,rfl,fun _ => rfl,fun _ => rfl,rfl⟩
  rw [ite_eq_right lt,decide_eq_false lt]
  exact ⟨_,rfl,fun _ => rfl,fun _ => rfl,rfl⟩

theorem CubicState.position
    (state : CubicState tr ptr layer₀ polys idx rhos claim mem)
    (ran : Resumes lib 89 post y (some 8) mem x) :
    ∃ m, CubicState tr ptr layer₀ polys idx rhos claim m ∧
      m (.localSlot 13) = .bits idx ∧ Resumes lib 89 post y (some 10) m x := by
  obtain ⟨m,ops,rest⟩ := ran.bounds (d := 15) (k := 10) ⟨_,_,_,rfl⟩
  have pos : m (.localSlot 13) = .bits idx :=
    ops.extract (lo := 4) (len := 1) state.current (by decide +kernel)
      (by intro _ h; rw [←overwrite h]; rfl)
  exact ⟨_,state.kept ((ops.kept (by decide +kernel)).write (d := 15) .vacant (by decide)),
    pos,rest⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
