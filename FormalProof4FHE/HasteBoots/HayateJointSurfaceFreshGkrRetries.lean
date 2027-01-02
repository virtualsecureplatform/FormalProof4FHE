module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrLayersInstall

@[expose] public section
/-! Use the finite source transcript as the decreasing measure for reciprocal retries. -/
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
def SessionGrowth (machine : Imports (State α T)) : Prop :=
  ∀ n k, Keeps (fun x => k ≤ (session n (written x)).length) machine.foreign

theorem instrument_growth (device : Imports (Base T)) (note : Erasure.Annotation α T) :
    SessionGrowth (instrument device note) := by
  intro n k i j x m q ans y ran h
  obtain ⟨⟨_,z⟩,_,eq⟩ := Option.map_eq_some_iff.mp ran
  cases eq
  change k ≤ (session n (written (Erasure.after x z _))).length
  generalize note i j (Erasure.project x) m q _ z = op
  cases op with
  | ordinary inputs ts =>
    change k ≤ (session n ((written x).issue ts)).length
    rw [session_issue,List.length_append]
    exact h.trans (Nat.le_add_right ..)
  | opening =>
    change k ≤ (session n (written x).enter).length
    rw [session_enter]
    exact h

theorem Resumes.session_length
    (ran : Resumes machine i post stop pc mem start)
    (growth : SessionGrowth machine) (n : Nat) :
    (session n (written start)).length ≤ (session n (written stop)).length := by
  obtain ⟨fuel,depth,path,run⟩ := ran
  let k := (session n (written start)).length
  have step := growth n k
  have safe : Keeps (fun x => k ≤ (session n (written x)).length) (handler machine fuel depth) := by
    intro i j x m q ans y ret
    unfold handler MachineCode.dispatch at ret
    split at ret
    · exact step.stack ret
    split at ret
    · obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp ret
      cases eq
      exact fun h => h
    exact step _ _ _ _ _ _ _ ret
  exact safe.loop (run.checked le_rfl) le_rfl

def remainingTokens (start stop : State α T) :=
  let n := (written start).closed.length
  (session n (written stop)).length - (session n (written start)).length

theorem SameSession.retry
    (draw : SameSession start mid (Feedback.coin label ns))
    (rest : Resumes machine i post stop pc mem mid) (growth : SessionGrowth machine) :
    remainingTokens mid stop < remainingTokens start stop := by
  have le := rest.session_length growth (written start).closed.length
  have extra := congrArg List.length draw.emits
  rw [List.length_append] at extra
  have four : (Feedback.coin label ns).length = 4 := rfl
  simp only [remainingTokens,draw.closed]
  omega

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
