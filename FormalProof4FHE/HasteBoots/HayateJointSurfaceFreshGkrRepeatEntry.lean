module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrRepeatViews

@[expose] public section
/-! Enter tuple_draw with the configuration table and preserve the enclosing request across its transcript writes. -/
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
theorem RepeatInput.draw_entry
    (st : RepeatInput ra mem)
    (fixed : value push (.vector ra.rows) = .vector ra.rows)
    (request : xs = [allocated ra.id,.bits n,endView (configTable ra.cfg) ra.rows])
    (size : xs.length = (sourceBody 88).arity) :
    DrawInput (.root (.allocation (2*ra.id+1))) (migrate push (configTable ra.cfg))
      n ra.rows (enter 88 mem xs) := by
  refine ⟨?_,?_,?_,st.table_read.enter fixed _ _⟩
  · exact MachineCode.arg (k := 0) (v := allocated ra.id) size (by rw [request];rfl)
  · exact MachineCode.arg (k := 1) (v := .bits n) size (by rw [request];rfl)
  exact MachineCode.arg (k := 2) (v := endView (configTable ra.cfg) ra.rows)
    size (by rw [request];rfl)

theorem RepeatState.invoke
    (st : RepeatState ra idx seen mem)
    (fixed : value push (.vector ra.rows) = .vector ra.rows)
    (calls : RepeatMethods machine rep layer cub)
    (ran : Resumes machine 82 post stop (some 6) mem start) :
    ∃ mid n fuel depth heap xs inner ans y m, SameSession start mid [] ∧
      rep.columns ra.config = some n ∧ Frame machine fuel depth 88 mid heap xs inner ans y ∧
      DrawInput (.root (.allocation (2*ra.id+1))) (migrate push (configTable ra.cfg))
        n ra.rows (enter 88 heap xs) ∧ RepeatState ra idx seen m ∧
      m (.localSlot 15) = ans.value ∧ Resumes machine 82 post stop (some 10) m y := by
  obtain ⟨_,_,_,s₁,a,cols,tx,size,t₁⟩ := st.columns calls ran
  obtain ⟨_,_,s₂,b,tx₁,len,view,t₂⟩ := a.table_view tx size calls t₁
  have wire := repeat_wire tx₁ len view
  obtain ⟨_,_,ev,_,call,rest⟩ :=
    t₂.child_call (k := 88) (d := 15) (pc := some 10) (by decide +kernel) (fun _ => rfl)
  obtain ⟨sent,taken₀⟩ := call.wired wire
  have live := wire.saved
  rw [←taken₀] at live
  obtain ⟨_,_,frame⟩ := call.frame
  have args := (b.kept live).toRepeatInput.draw_entry fixed sent frame.size
  have held := call.writer (id := ra.id) rfl (by rw [sent];rfl) live (by decide)
  exact ⟨_,_,_,_,_,_,_,_,_,_,s₁.silent s₂,cols,frame,args,b.across held,call.stored,rest⟩

def repeatDraw (pw table : List Datum) (u : Sextic) :=
  Datum.tuple [.vector pw,.vector table,sexticCell u]

def repeatLate := 12::13::14::repeatKeep

theorem RepeatState.ticket_count
    (st : RepeatState ra idx seen mem)
    (draw₀ : mem (.localSlot 15) = repeatDraw pw table u₀)
    (calls : RepeatMethods machine rep layer cub)
    (ran : Resumes machine 82 post stop (some 10) mem start) :
    ∃ mid m, SameSession start mid [] ∧ RepeatState ra idx seen m ∧
      m (.localSlot 12) = .vector pw ∧ m (.localSlot 13) = .vector table ∧
      m (.localSlot 14) = sexticCell u₀ ∧ m (.localSlot 24) = .bits seen.length ∧
      Resumes machine 82 post stop (some 15) m mid := by
  have sent : Wired 82 10 mem [localPointer 6] repeatKeep ∧
      taken 82 10 mem (.localSlot 12) = .vector pw ∧
      taken 82 10 mem (.localSlot 13) = .vector table ∧
      taken 82 10 mem (.localSlot 14) = sexticCell u₀ := by
    rw [←overwrite draw₀]
    exact ⟨⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩,rfl,rfl,rfl⟩
  obtain ⟨wire,a,b,c⟩ := sent
  obtain ⟨_,_,v,held,read,same,rfl,tail⟩ :=
    ran.read (d := 24) (fn := 2544) (pc := some 12) calls.index (by decide +kernel)
      (fun _ => rfl) wire
  simp only [vecLen,Loop.StdLib.length,HayateRustUllbcEval.vectorLen,localPointer,Datum.target,
    Addr.load,(held.slot_eq (by decide)).trans st.tickets,Datum.present,Option.bind_eq_bind,
    Option.bind_some] at read
  split at read <;> try contradiction
  cases read
  obtain ⟨_,ops,rest⟩ := tail.bounds (d := 27) (k := 15) ⟨_,_,_,rfl⟩
  have keep := (ops.kept (keep := 24::repeatLate) (by decide +kernel)).write
    (d := 27) .vacant (by decide)
  have live := (held.write (d := 24) (.bits seen.length) (by decide)).trans (keep.thin (by decide))
  exact ⟨_,_,same,st.kept live,(keep.slot_eq (by decide)).trans a,(keep.slot_eq (by decide)).trans b,
    (keep.slot_eq (by decide)).trans c,keep.slot_eq (by decide),rest⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
