module
public import FormalProof4FHE.HasteBoots.HayateJointVecStep

@[expose] public section
/-! The vector verifier and the joint packet verifier return
the same outcome, including the exact hash cursor. The theorem permits
arbitrary vector contents and malformed vector lengths. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open Wire Wire.Replay PublicCoin HayateDesign NativeFields
open WhirMultiProof (Raw baseValue)
open NativeRootMessage (Digest)
open HayateGoldSix (K)
open Rust (Vec Round elems takeN)
set_option maxRecDepth 20000
set_option maxHeartbeats 1700000
set_option exponentiation.threshold 1024

namespace Vectors
variable {a : Setup} {i : Fin 6} {w : Fin 1024} {p q : Plan K}

open Verifier (P firstView)
open Rust (schedule terminal)
variable {tail : Route q} {l : Plan.Layout (P a i) q} {c : Claim w} {u : Authentication}
    (src : PublicCoin.Source Response (.step l tail))
    (enc : (Route.step l tail).Format Goldilocks) (api : Backend) (f : Feed)

open NativeTranscript (utf8)
variable (rest : SetupTail) (role : Bool)

def start (c : Claim w) (H : Hash) (rest : SetupTail) (role : Bool) :=
  let key := setupInput role (rest role)
  let frames := [⟨128,utf8 "hayate/prs/batchfold/v1"⟩,⟨129,List.ofFn (H c.key)⟩,
    fieldFrame 1 (c.point.map value),fieldFrame 2 (c.targets.map value)]
  Cursor.feed H ⟨H key,[key,c.key],[]⟩ frames

theorem initial (ok : preflight i tail c u) (H : Hash) :
    start c H rest role = (packet i tail c u).start H rest role := by
  obtain ⟨p,t,_⟩ := answers _ _ _ _ ok
  rw [start,Verifier.Packet.start,header,p,t]
  rfl

def run (c : Claim w) (u : Authentication) (s : Cursor) :=
  sample api.hash f s [request 3 ((P a i).m*(P a i).t)] src.steps.1.points.read fun z t =>
    let t' := Cursor.feed api.hash t [fieldFrame 6 (u.answers.val.map value)]
    sample api.hash f t' [request 7 c.targets.length] ((standard a).draw w).read
      (transition src enc api f c u z)

theorem run_eq (ok : preflight i tail c u) (s : Cursor) :
    run src enc api f c u s = (packet i tail c u).run src enc api f s := by
  have more : transition src enc api f c u = (packet i tail c u).transition src enc api f :=
    funext fun z => funext fun mix => funext fun t => transition_eq src enc api f ok z mix t
  simp only [run,Verifier.Packet.run,(answers _ _ _ _ ok).2.2,more,c.size]
  rfl

def verifyAt (c : Claim w) (u : Authentication) :=
  if preflight i tail c u then
    run src enc api f c u (start c api.hash rest role) else Outcome.reject

theorem verifyAt_eq (c : Claim w) (u : Authentication) :
    verifyAt src enc api f rest role c u =
      if preflight i tail c u then (packet i tail c u).verify src enc api f rest role
      else Outcome.reject := by
  unfold verifyAt
  split
  · next h => rw [run_eq src enc api f h,initial rest role h]; rfl
  rfl

open Verifier (mainTail)
def verify (api : Backend) (f : Feed) (rest : SetupTail) (a : Setup) (role : Bool)
    (c : Claim w) (u : Authentication) :=
  if role then
    verifyAt (rotateSource liveRoots a) (mainFormat liveRoots a) api f rest true c u
  else
    verifyAt (switchSource liveRoots a) (keyFormat liveRoots a) api f rest false c u

def submit (a : Setup) (role : Bool) (c : Claim w) (u : Authentication) :
    Option (Verifier.Opening a) :=
  if role then
    if preflight 2 (mainTail a) c u then some (.inr (packet 2 (mainTail a) c u)) else none
  else
    if preflight 0 (.last (P a 1)) c u then some (.inl (packet 0 (.last (P a 1)) c u)) else none

theorem verify_eq (a : Setup) (role : Bool) (c : Claim w) (u : Authentication) :
    verify api f rest a role c u =
      ((submit a role c u).map (Verifier.Opening.verify api f rest)).getD .reject := by
  cases role <;> simp only [verify,submit,Bool.false_eq_true,↓reduceIte]
  · rw [verifyAt_eq (switchSource liveRoots a) (keyFormat liveRoots a)]
    split <;> rfl
  erw [verifyAt_eq (tail := mainTail a) (rotateSource liveRoots a) (mainFormat liveRoots a)]
  split <;> rfl

theorem accepts (a : Setup) (role : Bool) (c : Claim w) (u : Authentication) (s : Cursor) :
    verify api f rest a role c u = .done s ↔ ∃ pf,
      submit a role c u = some pf ∧ pf.verify api f rest = .done s := by
  rw [verify_eq]
  cases submit a role c u <;> simp

end Vectors

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
