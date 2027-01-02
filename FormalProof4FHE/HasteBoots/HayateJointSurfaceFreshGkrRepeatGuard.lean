module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrRepeat

@[expose] public section
/-! Establish the repetition counter and branch on the actual number in the request configuration. -/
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
variable {rep : RepeatOperations} {ra : RepeatArgs} {u₀ lhs rhs : Sextic} {mults : List Datum}
theorem RepeatState.across (st : RepeatState ra idx seen mem)
    (held : Across ra.id repeatKeep mem after) :
    RepeatState ra idx seen after :=
  ⟨⟨(held.slot_eq (by decide)).trans st.tx,(held.slot_eq (by decide)).trans st.request,
    (held.slot_eq (by decide)).trans st.cfg,(held.slot_eq (by decide)).trans st.counts,
    (held.slot_eq (by decide)).trans st.top,st.data.preserved held,st.mults.preserved held,
    st.evals.preserved held⟩,(held.slot_eq (by decide)).trans st.tickets,
    (held.slot_eq (by decide)).trans st.current⟩

theorem RepeatState.kept (st : RepeatState ra idx seen mem)
    (held : SavedSlots repeatKeep mem after) : RepeatState ra idx seen after :=
  st.across (Across.of_saved held)

theorem RepeatInput.initialize
    (args : RepeatInput ra mem) (tickets : mem (.localSlot 6) = .vector seen)
    (ran : Resumes lib 82 post y (some 0) mem x) :
    ∃ m, RepeatState ra 0 seen m ∧ Resumes lib 82 post y (some 1) m x := by
  obtain ⟨_,⟨held,pos⟩,tail⟩ := ran.local_step (pc := some 1)
    (test := fun m => SavedSlots [1,2,3,4,5,6] mem m ∧ m (.localSlot 7) = .bits 0)
    (fun _ _ => ⟨_,rfl,⟨fun _ => rfl,fun _ => rfl,rfl⟩,rfl⟩)
  exact ⟨_,⟨⟨(held.slot_eq (by decide)).trans args.tx,(held.slot_eq (by decide)).trans args.request,
    (held.slot_eq (by decide)).trans args.cfg,(held.slot_eq (by decide)).trans args.counts,
    (held.slot_eq (by decide)).trans args.top,args.data.kept held,args.mults.kept held,
    args.evals.kept held⟩,(held.slot_eq (by decide)).trans tickets,pos⟩,tail⟩

theorem RepeatState.size_read
    (st : RepeatState ra idx seen mem)
    (calls : RepeatMethods machine rep layer cub)
    (ran : Resumes machine 82 post stop (some 1) mem start) :
    ∃ mid m, SameSession start mid [] ∧ RepeatState ra idx seen m ∧
      m (.localSlot 9) = .bits idx ∧ m (.localSlot 10) = .bits ra.reps ∧
      Resumes machine 82 post stop (some 3) m mid := by
  have sent : Wired 82 1 mem [.pointer ra.cfg none] repeatKeep ∧
      taken 82 1 mem (.localSlot 9) = .bits idx := by
    rw [←overwrite st.current,←overwrite st.cfg]
    exact ⟨⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩,rfl⟩
  obtain ⟨wire,pos⟩ := sent
  obtain ⟨_,_,v,held,read,same,rfl,rest⟩ :=
    ran.read (d := 10) (fn := 2514) (pc := some 3) calls.times (by decide +kernel)
      (fun _ => rfl) wire
  rw [repeatCount,inspectShared,borrowOne,(st.data.saved held).read] at read
  have eq : Datum.bits ra.reps = v := Option.some.inj read
  subst v
  exact ⟨_,_,same,st.kept (held.write (d := 10) (.bits ra.reps) (by decide)),pos,root_eq ..,rest⟩

theorem RepeatState.guard
    (args : RepeatState ra idx seen mem)
    (index₀ : mem (.localSlot 9) = .bits idx) (length₀ : mem (.localSlot 10) = .bits ra.reps)
    (ran : Resumes lib 82 post y (some 3) mem x)
    (le : idx ≤ ra.reps) (fit : ra.reps < 2^64) :
    ∃ m, RepeatState ra idx seen m ∧
      Resumes lib 82 post y (some (if idx < ra.reps then 6 else 7)) m x := by
  apply ran.local_exit (check := fun m => SavedSlots repeatKeep mem m ∧
    m (.localSlot 8) = .bits (Visitor.ltWord idx ra.reps)) rfl
  · rw [←overwrite index₀,←overwrite length₀]
    exact ⟨_,rfl,⟨fun _ => rfl,fun _ => rfl,rfl⟩,rfl⟩
  rintro m ⟨keep,bit⟩
  simp only [Visitor.ltWord,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (le.trans_lt fit),
    Nat.mod_eq_of_lt fit] at bit
  suffices ∃ m', runExit lib 82 3 m =
      some (some (if idx < ra.reps then 6 else 7),m') ∧ SavedSlots repeatKeep m m' by
    obtain ⟨_,hit,save⟩ := this
    exact ⟨_,hit,args.kept (keep.trans save)⟩
  rw [←overwrite bit]
  by_cases lt : idx < ra.reps
  · rw [ite_eq_left lt,decide_eq_true lt]
    exact ⟨_,rfl,fun _ => rfl,fun _ => rfl,rfl⟩
  rw [ite_eq_right lt,decide_eq_false lt]
  exact ⟨_,rfl,fun _ => rfl,fun _ => rfl,rfl⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
