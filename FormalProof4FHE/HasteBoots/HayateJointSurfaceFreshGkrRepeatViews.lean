module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrRepeatGuard

@[expose] public section
/-! Identify the column count and exact table reborrow supplied to the tuple sampler. -/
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
theorem RepeatInput.table_read (args : RepeatInput ra mem) :
    OuterRead (configTable ra.cfg) (.vector ra.rows) mem := by
  refine ⟨args.data.outer,?_⟩
  rw [configTable,Addr.load,args.data.read]
  rfl

theorem RepeatState.columns
    (st : RepeatState ra idx seen mem)
    (calls : RepeatMethods machine rep layer cub)
    (ran : Resumes machine 82 post stop (some 6) mem start) :
    ∃ mid m n, SameSession start mid [] ∧ RepeatState ra idx seen m ∧
      rep.columns ra.config = some n ∧ m (.localSlot 16) = allocated ra.id ∧
      m (.localSlot 17) = .bits n ∧ Resumes machine 82 post stop (some 8) m mid := by
  have sent : Wired 82 6 mem [.pointer ra.cfg none] repeatKeep ∧
      taken 82 6 mem (.localSlot 16) = allocated ra.id := by
    rw [←overwrite st.tx,←overwrite st.cfg]
    exact ⟨⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩,rfl⟩
  obtain ⟨wire,tx⟩ := sent
  obtain ⟨_,_,v,held,read,same,rfl,rest⟩ :=
    ran.read (d := 17) (fn := 1345) (pc := some 8) calls.columns (by decide +kernel)
      (fun _ => rfl) wire
  simp only [RepeatOperations.size,inspectShared,borrowOne,(st.data.saved held).read,
    Option.bind_eq_bind,Option.bind_some] at read
  obtain ⟨n,got,rfl⟩ := Option.map_eq_some_iff.mp read
  exact ⟨_,_,_,same,st.kept (held.write (d := 17) (.bits n) (by decide)),got,tx,root_eq ..,rest⟩

theorem RepeatState.table_view
    (st : RepeatState ra idx seen mem)
    (tx : mem (.localSlot 16) = allocated ra.id) (size : mem (.localSlot 17) = .bits n)
    (calls : RepeatMethods machine rep layer cub)
    (ran : Resumes machine 82 post stop (some 8) mem start) :
    ∃ mid m, SameSession start mid [] ∧ RepeatState ra idx seen m ∧
      m (.localSlot 16) = allocated ra.id ∧ m (.localSlot 17) = .bits n ∧
      m (.localSlot 20) = endView (configTable ra.cfg) ra.rows ∧
      Resumes machine 82 post stop (some 9) m mid := by
  have wire : Wired 82 8 mem [.pointer ra.cfg none] (16::17::repeatKeep) := by
    rw [←overwrite st.cfg]
    exact ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩
  obtain ⟨_,_,v,held,read,same,rfl,rest⟩ :=
    ran.read (d := 20) (fn := 1965) (pc := some 9) calls.table (by decide +kernel)
      (fun _ => rfl) wire
  rw [configView,(st.toRepeatInput.table_read.saved held).read] at read
  have eq : endView (configTable ra.cfg) ra.rows = v := Option.some.inj read
  subst v
  have keep := held.write (d := 20) (endView (configTable ra.cfg) ra.rows) (by decide)
  exact ⟨_,_,same,st.kept (keep.thin (by decide)),(keep.slot_eq (by decide)).trans tx,
    (keep.slot_eq (by decide)).trans size,root_eq ..,rest⟩

theorem repeat_wire
    (tx : mem (.localSlot 16) = allocated id) (size : mem (.localSlot 17) = .bits n)
    (view : mem (.localSlot 20) = endView ptr rows) :
    Wired 82 9 mem [allocated id,.bits n,endView ptr rows] repeatKeep := by
  have first : front 82 9 mem = lastFront 82 9 0 mem := rfl
  have step₀ := front_step (i := 82) (j := 9) (off := 0)
    (by intro block hit; cases hit; rfl)
    (borrow_run (dst := 19) (a := 58632) (b := 11274) (c := 533) (e := 58734) view)
  have eq := first.trans step₀
  constructor <;> rw [taken,eq,←overwrite tx,←overwrite size]
  · rfl
  exact ⟨fun _ => rfl,fun _ => rfl,rfl⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
