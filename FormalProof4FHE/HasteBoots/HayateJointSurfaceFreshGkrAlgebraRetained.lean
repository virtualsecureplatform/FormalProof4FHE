module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrAlgebraRecord

@[expose] public section
/-! Preserve the proof record through the child-fork write to the outer transcript. -/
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
variable {pw : List Datum} {ns' : List Nat}
open Erasure (Base instrument)
variable {draw : DrawOperations}
variable {rep : RepeatOperations} {ra : RepeatArgs} {u₀ lhs rhs : Sextic} {mults : List Datum}
variable {ta : TopArgs} {logical reps : Nat} {slots : List Datum}
open Loop.Wiring.Scratch (splitSteps locals_kept)
open HayateRustEntry (Entry)
variable {ver : Entry} {path : List (Passage (State α T))}
    {hit hit' : Passage (State α T)} {words : LookupTape}
variable {g : AlgebraArgs}
open HayateRustRun (Line)
variable {input₀ : Input α (State α T)} {point : Decode α (State α T)}
    {line : Line α S} {path₀ : List (Passage (State α T))}
    {seedHit topHit layerHit : Passage (State α T)} {ev₁ ev₂ ev₃ : Receipt}
variable {baseHit : Passage (State α T)}
open Parents (Nested Sends)
variable {ℓ tx : Nat} {b : Bool}
variable {inside : Heap}
theorem transition_inner (step : Transition lib i j mem after)
    (sig : childDest i j = some (k,d)) :
    ∃ x y ev inner, InnerCall lib i j k d mem after x y ev inner := by
  obtain ⟨p,fuel,depth,ok,rfl,rfl,rfl⟩ := step
  cases ev : p.event with
  | none =>
    have run := ok.called
    rw [ev] at run
    have quiet := run.absent.1
    simp only [childDest,ok.hit,Option.bind_eq_bind,Option.bind_some] at sig
    cases last : p.raw.exit <;> rw [last] at quiet sig <;> contradiction
  | some r => exact ⟨_,_,r,receipt_inner ok rfl ev sig⟩

theorem Across.row (save : Across tx keep mem after) (apart₀ : tx ≠ ℓ) :
    RowKept keep ℓ mem after := by
  obtain ⟨_,held⟩ := save
  refine RowKept.trans ?_ (row_kept held)
  intro r ok
  cases r with
  | global => contradiction
  | localSlot _ => rfl
  | allocation d =>
    have eq : ℓ = d := by simpa [rowTarget] using ok
    subst d
    exact away (by simpa using apart₀.symm)

theorem AlgebraEntry.outer (st : AlgebraEntry g ℓ tx mem) (k : Nat) :
    OuterRef (lookupField g.proof k) := by
  intro d
  change base g.proof ≠ _
  rw [st.atRoot]
  nofun

theorem AlgebraEntry.ready (st : AlgebraEntry g ℓ tx mem)
    (rows : mem (.localSlot 8) = .vector g.rows)
    (requests : mem (.localSlot 27) = endView algebraRequests g.rows) :
    AlgebraReady g mem := by
  refine ⟨st.proof,st.plain,rows,requests,⟨st.outer 0,?_⟩,⟨st.outer 1,?_⟩,
    ⟨st.outer 2,?_⟩,⟨st.outer 3,?_⟩⟩
  all_goals rw [lookupField,Addr.load,st.record];rfl

theorem fork_wire (ver : Entry) (txRef : mem (.localSlot 123) = txCell tx)
    (counts : mem (.localSlot 125) = endView ptr mults) :
    Wired (algebraFor ver) 88 mem [txCell tx,endView ptr mults] algebraKeep := by
  have first : front 23 88 mem = lastFront 23 88 0 mem := rfl
  have step₀ := front_step (i := 23) (j := 88) (off := 0)
    (by intro block hit; cases hit; rfl)
    (borrow_run (dst := 124) (a := 46838) (b := 46828) (c := 533) (e := 46837) counts)
  have eq := first.trans step₀
  suffices Wired 23 88 mem [txCell tx,endView ptr mults] algebraKeep by
    cases ver <;> exact ⟨this.args_eq,this.saved⟩
  constructor <;> rw [taken,eq,←overwrite txRef]
  · rfl
  exact ⟨fun _ => rfl,fun _ => rfl,rfl⟩

theorem AlgebraEntry.fork_shared {root : Nat}
    (st : AlgebraEntry g ℓ tx mem)
    (safe : RowStorage lib) (walk : Walk lib (algebraFor ver) [86,88] mem after) :
    tx ≠ root → RowKept algebraKeep root mem after := by
  intro apart₀
  obtain ⟨m,a,b⟩ := walk.uncons
  obtain ⟨mid,ev,read⟩ := pure_step (d := 125) (fn := 1349) a
    (safe.slice ver) (by cases ver <;> rfl)
  have head : mid (.localSlot 126) = .pointer (lookupField g.proof 0) none := by
    apply read.ops.extract (lo := 13) (len := 2) st.proof (by cases ver <;> rfl)
    intro m live
    rw [←overwrite live]
    cases ver <;> rfl
  have recv : mid (.localSlot 123) = txCell tx := by
    apply read.ops.extract (lo := 8) (len := 1) st.txRef (by cases ver <;> rfl)
    intro m live
    rw [←overwrite live]
    cases ver <;> rfl
  have tx₀ := ((read.after_locals (keep := [123]) (by cases ver <;> rfl)
    (by decide)).slot_eq (by decide)).trans recv
  have sent := (read.moved 0 126 (by cases ver <;> rfl)).trans (congrArg some head)
  have loaded : OuterRead (lookupField g.proof 0) (.vector g.mults) mem :=
    ⟨st.outer 0,by rw [lookupField,Addr.load,st.record];rfl⟩
  have wire := fork_wire ver tx₀ (read.outer_view sent loaded (by cases ver <;> rfl))
  obtain ⟨_,_,_,_,child⟩ := transition_inner (k := 67) (d := 122) b.single (by cases ver <;> rfl)
  obtain ⟨args,eq⟩ := child.wired wire
  have live := wire.saved
  rw [←eq] at live
  have keep₀ := child.writer (id := tx) rfl (by rw [args];rfl) live (by decide)
  exact (row_kept (read.kept (by cases ver <;> rfl) (by decide))).trans (keep₀.row apart₀)

theorem AlgebraEntry.fork
    (st : AlgebraEntry g ℓ tx mem)
    (safe : RowStorage lib) (walk : Walk lib (algebraFor ver) [86,88] mem after) :
    RowKept algebraKeep ℓ mem after :=
  st.fork_shared safe walk st.apart₀

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
