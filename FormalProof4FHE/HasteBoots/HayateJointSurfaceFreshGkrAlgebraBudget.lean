module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrAlgebraArrays

@[expose] public section
/-! Force correct_totals to succeed on the original tables and shifted budget -/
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
variable {total : List Datum → List Datum → Nat → Option Bool}


theorem AlgebraBudget.views
    (st : AlgebraBudget g n j d mem) (calls : SizeChecks lib (algebraFor ver) total)
    (read : Transition lib (algebraFor ver) 80 mem after) :
    AlgebraBudget g n j d after ∧ after (.localSlot 113) = endView algebraRequests g.rows ∧
    after (.localSlot 115) = endView (lookupField g.proof 0) g.mults := by
  obtain ⟨m,ev,call⟩ := pure_step (d := 115) (fn := 1349) read calls.counts
    (by cases ver <;> rfl)
  have ready := st.input.ready
  have view : m (.localSlot 113) = endView algebraRequests g.rows :=
    call.ops.slice (lo := 7) (a := 46663) (b := 19642) (c := 533) (e := 46824)
      ready.requests (by cases ver <;> rfl) (by cases ver <;> rfl)
  have ref : m (.localSlot 116) = .pointer (lookupField g.proof 0) none := by
    apply call.ops.extract (lo := 12) (len := 2) ready.proof (by cases ver <;> rfl)
    intro _ live
    rw [←overwrite live]
    cases ver <;> rfl
  have sent := (call.moved 0 116 (by cases ver <;> rfl)).trans (congrArg some ref)
  have saved := call.after_locals (keep := [113]) (by cases ver <;> rfl) (by decide)
  exact ⟨st.kept (call.kept (by cases ver <;> rfl) (by decide)),
    (saved.slot_eq (by decide)).trans view,call.outer_view sent ready.counts (by cases ver <;> rfl)⟩

theorem AlgebraBudget.correct
    (st : AlgebraBudget g n j d mem) (calls : SizeChecks lib (algebraFor ver) total)
    (view : mem (.localSlot 113) = endView algebraRequests g.rows)
    (counts : mem (.localSlot 115) = endView (lookupField g.proof 0) g.mults)
    (read : Transition lib (algebraFor ver) 82 mem m₀)
    (edge : OnEdge lib (algebraFor ver) 85 86 m₀ after) :
    total g.rows g.mults (2^n) = some true := by
  have first : front 23 82 mem = lastFront 23 82 0 mem := rfl
  have step₀ := front_step (i := 23) (j := 82) (off := 0)
    (by intro block hit; cases hit; rfl)
    (borrow_run (dst := 114) (a := 46831) (b := 46828) (c := 533) (e := 46830) counts)
  have eq := first.trans step₀
  let args := [endView algebraRequests g.rows,endView (lookupField g.proof 0) g.mults,
    Datum.bits (2^n)]
  have at23 : Wired 23 82 mem args budgetKeep := by
    constructor <;> rw [taken,eq,←overwrite view,←overwrite st.budget]
    · rfl
    exact ⟨fun _ => rfl,fun _ => rfl,rfl⟩
  have wire : Wired (algebraFor ver) 82 mem args budgetKeep := by
    cases ver <;> exact ⟨at23.args_eq,at23.saved⟩
  obtain ⟨result₀,_,_⟩ := calls.budget.read_result (d := 112) (fn := 1350) read
    (by cases ver <;> rfl) wire (by decide)
  have live := wire.saved
  have ready := st.input.ready
  have a : borrowSlice (taken (algebraFor ver) 82 mem) (endView algebraRequests g.rows) =
      some g.rows := vector_view (factor_load ((live.slot_eq (by decide)).trans ready.rows))
  have b : borrowSlice (taken (algebraFor ver) 82 mem)
      (endView (lookupField g.proof 0) g.mults) = some g.mults :=
    vector_view (ready.counts.saved live).read
  simp only [checkBudget,args,a,b,Option.bind_eq_bind,Option.bind_some] at result₀
  obtain ⟨t,actual,out⟩ := Option.bind_eq_some_iff.mp result₀
  cases t with
  | true => exact actual
  | false =>
    have bad : m₀ (.localSlot 112) = .bits 0 := (Option.some.inj out).symm
    have clash : 86 = 87 := by
      apply edge_fixed_next edge
      intro x fuel depth
      rw [←overwrite bad]
      cases ver <;> exact ⟨_,rfl⟩
    contradiction

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
