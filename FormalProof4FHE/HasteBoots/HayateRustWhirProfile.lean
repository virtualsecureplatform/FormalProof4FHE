module
public import FormalProof4FHE.HasteBoots.HayateRustWidths
public import FormalProof4FHE.HasteBoots.HayateRustDispatch
public import FormalProof4FHE.HasteBoots.HayateRustRounds

@[expose] public section
/-!
# Propagate WHIR sample and round counts through the release call graph
-/
namespace FormalProof4FHE.HasteBoots.HayateRustWhirProfile

open HayateRustFlow HayateRustCalls HayateRustSource
open HayateRustReservedLabels (letters occurs)
open HayateRustDispatch (Configured)
open HayateRustRounds (publicParams)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {α : Type} {i : Nat} {a : Call α}
/-- The selected public roles fix both the BEEP setting and the
    schedule length. The submitted opening remains arbitrary. -/
def Counts (lifted : Bool) (inner : Value α) : Prop :=
  inner.get 8 = .word 0 ∧ (inner.get 2).len = if lifted then 4 else 3

structure Role (lifted : Bool) (v : Value α) : Prop where
  configured : Configured lifted v
  counts : Counts lifted (publicParams lifted v)

def Roles (v : Value α) :=
  Role true ((v.get 1).get 0) ∧ Role false ((v.get 1).get 2)

def Main (v : Value α) :=
  Role true (v.get 0) ∧ Role false ((v.get 8).get 0)

/-- These standalone examples are outside the prepared API. The other
    methods can only be entered by a non-selected dispatch branch. -/
def excluded (i : Nat) : Bool :=
  [callDirect.id,callBatch.id,callPrefix.id,callWired.id,helper44.id,helper45.id,
   helper58.id,helper59.id,helper69.id,helper70.id,helper88.id,helper89.id,
   helper101.id,helper102.id,helper110.id,plainOutsideFold.id,liftOutsideFold.id,
   plainChecksOutsideFold.id,liftChecksOutsideFold.id,helper73.id,helper81.id,
   plainStepOutsideFold.id,liftStepOutsideFold.id].contains i

def test (i : Nat) : Option (∀ α : Type, (Nat → Value α) → Prop) :=
  if excluded i then some fun _ _ => False
  else if i ∈ [callReadyDirect.id,callReadyBatch.id,callReadyPrefix.id,callReadyWired.id,
      serveDirect.id,serveBatch.id,servePrefix.id,serveWired.id] then
    some fun _ a => Roles ((a 0).get 0)
  else if i ∈ [v16.id,batch16.id,v17.id,general.id,wired.id] then
    some fun _ a => Roles (a 0)
  else if i ∈ [direct.id,fused.id,prefixed.id] then
    some fun _ a => Main (a 0)
  else if i ∈ [handoff.id,handoffs.id,key.id,keyBatch.id] then
    some fun _ a => Role false ((a 1).get 0)
  else if i ∈ [plainEntryTrait.id,liftEntryTrait.id,plainEntry.id,liftEntry.id,dispatch.id] then
    some fun _ a => ∃ b, Role b (a 0)
  else if i = batchFold.id then
    some fun _ a => Counts true ((a 1).get 3)
  else if i = batchFoldPlain.id then
    some fun _ a => Counts false (a 1)
  else if i ∈ [lift.id,liftChecks.id] then
    some fun _ a => Counts true ((a 0).get 3)
  else if i ∈ [plain.id,plainChecks.id] then
    some fun _ a => Counts false (a 0)
  else if i ∈ [helper85.id,helper86.id] then
    some fun _ a => a 2 = .word 0
  else if i ∈ [plainStep.id,liftStep.id] then
    some fun _ a => (a 1).get 3 = .word 0
  else if i = beep.id then some fun _ a => a 6 = .word 0
  else none

def safe : Target → Call α → Prop
  | .body i => fun a => ((test i).getD fun _ _ => True) α a.arg
  | .foreign _ => fun _ => True

theorem off (a : Call α) (ok : safe (.body beep.id) a) : a.arg 6 = .word 0 := ok

def needs : Target → Bool
  | .body i => (test i).isSome
  | .foreign _ => false

theorem default_test (name : Target) (clear : needs name = false) (a : Call α) :
    safe name a := by
  cases name with
  | foreign => trivial
  | body i =>
    have eq : test i = none := Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp clear)
    rw [safe,eq]
    trivial

def entries : List (Nat × Nat) := [
  (direct.id,20),(direct.id,21),(direct.id,22),(fused.id,13),(fused.id,14),(fused.id,15),
  (prefixed.id,18),(prefixed.id,19),(prefixed.id,20),
  (handoff.id,1),(handoffs.id,1),(key.id,16),(keyBatch.id,15),
  (plainEntryTrait.id,1),(liftEntryTrait.id,1),(plainEntry.id,1),(liftEntry.id,1)]

def choices : List (Nat × Nat) := [
  (dispatch.id,11),(dispatch.id,12),(dispatch.id,13),(dispatch.id,14),
  (dispatch.id,15),(dispatch.id,16)]

def rounds : List (Nat × Nat) := [
  (batchFold.id,9),(batchFoldPlain.id,9),(lift.id,1),(plain.id,1),
  (liftChecks.id,3),(plainChecks.id,3),(helper85.id,1),(helper86.id,1),
  (plainStep.id,8),(liftStep.id,9)]

def routes : List (Nat × Nat) :=
  HayateRustWidths.wrappers ++ HayateRustWidths.parameters ++ entries ++ choices ++ rounds

def covered (i l : Nat) :=
  if needs ((library i).sites l).target then excluded i || decide ((i,l) ∈ routes) else true

set_option maxHeartbeats 95000000 in
set_option maxRecDepth 65000 in
private theorem all : (List.range 183).all (fun i =>
    (letters (library i).plan).all (covered i)) = true := by decide +kernel

theorem coverage {D : Type} {es : List (Event D)} {e : Event D} (top : i < 183)
    (order : Follows (library i).plan es) (used : e ∈ es) (input : safe (.body i) a)
    (active : needs ((library i).sites e.letter).target = true) : (i,e.letter) ∈ routes := by
  have check := List.all_eq_true.mp (List.all_eq_true.mp all i (List.mem_range.mpr top))
    _ (occurs order _ used)
  rw [covered,ite_eq_left active] at check
  rcases Bool.or_eq_true_iff.mp check with bad|ok
  · rw [safe,test,ite_eq_left bad] at input
    exact False.elim input
  exact of_decide_eq_true ok
open HayateRustDispatch (possible permits verifier tag include_guard)

set_option maxHeartbeats 8000000 in
private theorem allowed (b same : Bool) :
    confines (narrow dispatch.code dispatch.guards (possible b same))
      (permits b same) (dispatch.reachable b same) = true := by
  cases b <;> cases same <;> decide +kernel

/-- Even the proof tag is arbitrary here. Each use of an opening site
    in a successful frame has the branch selected by the parameters. -/
theorem dispatch_site {D : Type} {es : List (Event D)} {e : Event D}
    {m : Model α} {r : Local α} {b : Bool}
    (role : Role b (a.arg 0))
    (active : Accepts ((library dispatch.id).active m a r) es)
    (used : e ∈ es) (lo : 11 ≤ e.letter) (hi : e.letter ≤ 16) :
    e.letter = verifier b := by
  let same := (a.arg 5).tag == tag b
  have subset : Accepts (narrow dispatch.code dispatch.guards (possible b same)) es :=
    accepts_narrow (f := fun g => g.admits (eval m a r g.expr).tag)
      (fun g _ p => include_guard r role.configured g p) active
  have pass := confined (allowed b same) subset e used
  simp [permits,lo,hi] at pass
  exact pass.2
end
end FormalProof4FHE.HasteBoots.HayateRustWhirProfile
