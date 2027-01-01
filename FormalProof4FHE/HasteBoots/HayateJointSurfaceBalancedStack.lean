module
public import FormalProof4FHE.HasteBoots.HayateJointSurfacePortReply

@[expose] public section
/-! Propagate port and script evidence through the raw recursive Rust evaluator. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 30000
set_option exponentiation.threshold 1024

namespace Caller
open HayateRustCalls (Call Value)
open HayateLocations (Version)
open HayateDesign (Setup)
open InputIndexedOracle (World)
open HayateFlow (Cursor)
open ByteOracle.Xof.Deferred (Request)
open HayateGeometryLayout renaming native → rowLayout
variable {α S T : Type} {b b' : Bool} {v v' : Version} {k k' n n' : ℕ}
    {obj : Setup → Bool → Value α} {a : Setup} {w : World} {c : Call α} {cur : Cursor}
    {q : Request n} {q' : Request n'} {pf pf' : Vectors.Proof}
    {op : Opening n} {op' : Opening n'} {reg : ArgumentsAt α}
open MachineCode.Erasure (State Base Book Note project after decorate instrument)
open HayateRustTokens (Token)
open Wire (Bytes)
open Logged (Sent Router)
variable {origin mid dest : Cursor} {start stop : State α T} {target : Base T}
    {ts us : List Token} {xs ys : List Bytes} {tag : Note α} {method : Logged.Method α T}
    {ans : HayateRustUllbcCall.Reply} {router : Router α T} {lib : MachineCode.Imports (Base T)}
    {i j : Nat} {mem : HayateRustUllbcHeap.Heap} {req : HayateRustUllbcCall.Request}

theorem Balanced.foreign (initial : Balanced obj a w origin start)
    (imports : router.Handles obj a w lib)
    (hit : (instrument lib (router.note obj a w)).foreign i j start mem req =
      some (ans,stop)) :
    Balanced obj a w origin stop := by
  unfold instrument at hit
  obtain ⟨⟨reply,target⟩,ret,eq⟩ := Option.map_eq_some_iff.mp hit
  cases eq
  obtain ⟨tag,ok⟩ := imports.response _ _ _ _ _ _ _ ret
  simp only [Router.note,Logged.Method.run_iff.mpr ok]
  exact initial.respond ok

open MachineCode
open HayateRustUllbcHeap (Heap Datum)
open HayateRustUllbcCall (Reply)
variable {publicLib : Imports S} {fuel gas depth : Nat}
    {h : Handler S} {P : S → Prop} {pc : Option Nat} {post : Heap} {x y : S}
    {xs₀ : List Datum}

def Keeps (P : S → Prop) (h : Handler S) :=
  ∀ i j x mem req ans y, h i j x mem req = some (ans,y) → P x → P y

theorem Keeps.observed {exit : HayateRustUllbc.End} {event : Option Receipt}
    (keeps : Keeps P h) (ok : Observed h i j x mem exit post y event) :
    P x → P y := by
  cases ok with
  | localOnly => exact id
  | invoked _ _ _ call => exact keeps _ _ _ _ _ _ _ call.called

theorem Keeps.loop {cleanup : HayateRustUllbcExit.Dispose}
    (keeps : Keeps P h)
    (exec : run h cleanup i gas pc mem x = some (post,y)) :
    P x → P y := by
  obtain ⟨steps,trace,bound⟩ := recorded exec
  clear exec bound
  induction trace with
  | done => exact id
  | cons v _ ih => exact fun init => ih (keeps.observed v.called init)

theorem Keeps.stack (step : Keeps P publicLib.foreign)
    (exec : MachineCode.children publicLib fuel depth i x mem xs₀ = some (ans,y)) :
    P x → P y := by
  induction depth generalizing i x mem xs₀ ans y with
  | zero => contradiction
  | succ d ih =>
    obtain ⟨post,frame⟩ := child_iff.mp exec
    have safe : Keeps P (MachineCode.handler publicLib fuel d) := by
      intro i j x mem req ans y ret
      unfold MachineCode.handler MachineCode.dispatch at ret
      split at ret
      · exact ih ret
      split at ret
      · obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp ret
        cases eq
        exact id
      exact step _ _ _ _ _ _ _ ret
    exact safe.loop frame.ran

theorem Balanced.evaluated
    (imports : router.Handles obj a w lib)
    (exec : MachineCode.children (instrument lib (router.note obj a w)) fuel depth i
      (decorate target Book.empty) mem xs₀ = some (ans,stop)) :
    Balanced obj a w target.1 stop :=
  Keeps.stack (fun _ _ _ _ _ _ _ ret initial => Balanced.foreign initial imports ret)
    exec (balanced_start obj a w target)

end Caller
end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
