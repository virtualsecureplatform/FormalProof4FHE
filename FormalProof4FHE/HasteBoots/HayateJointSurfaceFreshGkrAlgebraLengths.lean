module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrAlgebraSize

@[expose] public section
/-! Read the header and check the number of submitted top product pairs -/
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


structure AlgebraBudget (g : AlgebraArgs) (n j d : Nat) (m : Heap) : Prop where
  input : AlgebraSize g n j d m
  budget : m (.localSlot 93) = .bits (2^n)

theorem AlgebraBudget.kept (st : AlgebraBudget g n j d mem)
    (save : SavedSlots budgetKeep mem after) : AlgebraBudget g n j d after :=
  ⟨st.input.kept (save.thin (List.subset_cons_of_subset _ (by exact fun _ h => h))),
    (save.slot_eq (by decide)).trans st.budget⟩

theorem AlgebraSize.top_size
    (st : AlgebraSize g n j d mem) (calls : SizeChecks lib (algebraFor ver) total)
    (clean : lib.cleanup = Parents.discard)
    (read : Transition lib (algebraFor ver) 49 mem m₀)
    (edge : OnEdge lib (algebraFor ver) 52 56 m₀ after) :
    AlgebraBudget g n j d after ∧ g.top.length = j := by
  have wire : Wired (algebraFor ver) 49 mem [.pointer (lookupField g.proof 1) none] [] := by
    rw [←overwrite st.dimension,←overwrite st.ready.proof]
    cases ver <;> exact ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩
  have sig : producer (algebraFor ver) 49 = some (96,897) := by cases ver <;> rfl
  have head := calls.evals.vec_length read sig wire st.ready.evals.outer st.ready.evals.read
  obtain ⟨_,_,call⟩ := pure_step read calls.evals sig
  have power := ((call.after_locals (keep := [93]) (by cases ver <;> rfl)
    (by decide)).slot_eq (by decide)).trans (st.shift call.ops)
  have now : AlgebraBudget g n j d m₀ :=
    ⟨st.kept (call.kept (by cases ver <;> rfl) (by decide)),power⟩
  refine ⟨now.kept (quiet_saved edge.transition clean (by cases ver <;> rfl)
    (by cases ver <;> rfl)),?_⟩
  apply edge.equal_words (slot := 95) (algebra_bound ver) (by cases ver <;> decide +kernel)
    _ head.2 now.input.jobs.2
  rw [←head.store,←now.input.jobs.store]
  cases ver <;> rfl

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
