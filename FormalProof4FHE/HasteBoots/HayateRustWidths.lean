module
public import FormalProof4FHE.HasteBoots.HayateRustDrawSites
public import FormalProof4FHE.HasteBoots.HayateRustReservedLabels

@[expose] public section
/-!
# Certify the complete set of calls that propagate challenge sizes
-/
namespace FormalProof4FHE.HasteBoots.HayateRustWidths

open HayateRustFlow HayateRustCalls HayateRustSource
open HayateRustReservedLabels (letters occurs vector)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {α : Type} {i : Nat}
def Lanes (v : Value α) := v.get 1 = .word 8
def Column (v : Value α) := Lanes v ∧ (v.get 0).num ≤ 21
def Shape (v : Value α) := Lanes v ∧ (v.get 0).num ≤ 64

def Roles (v : Value α) := Column ((v.get 1).get 0) ∧ Column ((v.get 1).get 2)

structure Key (v : Value α) : Prop where
  coefficients : Column (v.get 0)
  evaluations : Column (v.get 1)
  input : Lanes (v.get 3)

structure Main (v : Value α) : Prop where
  coefficients : Column (v.get 0)
  evaluations : Column (v.get 1)
  accumulator : Lanes ((v.get 6).get 0)
  monomial : Column (v.get 7)
  switching : Key (v.get 8)
/-- Only callers visible from a prepared entry can be used. The four
standalone examples take different arguments and cannot be entered
recursively from a prepared verifier. -/
def test (i : Nat) : Option (∀ α : Type, (Nat → Value α) → Prop) :=
  if i ∈ [callDirect.id,callBatch.id,callPrefix.id,callWired.id] then
    some fun _ _ => False
  else if i ∈ [callReadyDirect.id,callReadyBatch.id,callReadyPrefix.id,callReadyWired.id,
      serveDirect.id,serveBatch.id,servePrefix.id,serveWired.id] then
    some fun _ a => Roles ((a 0).get 0)
  else if i ∈ [v16.id,batch16.id] then
    some fun _ a => Roles (a 0)
  else if i ∈ [v17.id,general.id] then
    some fun _ a => Roles (a 0) ∧ (a 2).len ≤ 1024
  else if i = wired.id then
    some fun _ a => Roles (a 0) ∧ ((a 2).get 1).len ≤ 1024
  else if i ∈ [direct.id,fused.id] then
    some fun _ a => Main (a 0)
  else if i = prefixed.id then
    some fun _ a => Main (a 0) ∧ (a 2).len ≤ 1024
  else if i ∈ [handoff.id,handoffs.id,key.id,keyBatch.id] then
    some fun _ a => Key (a 1)
  else if i = rotationLoop.id then
    some fun _ a => Main ((a 1).get 0)
  else if i = rotationStep.id then
    some fun _ a => Main (((a 1).get 1).get 0)
  else if i = extractLoop.id then
    some fun _ a => Shape ((a 1).get 0)
  else if i = extractStep.id then
    some fun _ a => Shape (((a 1).get 1).get 0)
  else if i ∈ [knownLoop.id,knownPoint.id] then
    some fun _ a => Lanes (a 1)
  else if i = knownStep.id then
    some fun _ a => Lanes ((a 1).get 1)
  else if i ∈ [accumulator.id,accBind.id] then
    some fun _ a => Lanes (((a 4).get 0).get 0)
  else if i = matrixPoint.id then
    some fun _ a => a 2 = .word 8
  else if i ∈ [hadamard.id,relation.id,zero.id,zeroRounds.id,helper39.id] then
    some fun _ a => Shape (a 1)
  else if i = monomial.id then
    some fun _ a => Column (a 2)
  else if i = prefixMono.id then
    some fun _ a => Column (a 3) ∧ (a 7).num ≤ 1024
  else if i = checks.id then
    some fun _ a => Shape (a 2)
  else if i ∈ [helper40.id,packedRounds.id] then
    some fun _ a => Lanes (a 1)
  else if i ∈ [helper54.id,packedVisits.id] then
    some fun _ a => a 1 = .word 8
  else none

def Limited (a : Call α) := ∀ n, a.arg 2 = .word n → n ≤ 548

def accepts : Target → Call α → Prop
  | .body i => fun a => ((test i).getD fun _ _ => True) α a.arg
  | .foreign name => if name = vector then Limited else fun _ => True

def needs : Target → Bool
  | .body i => (test i).isSome
  | .foreign name => name == vector

theorem default_test (name : Target) (off : needs name = false) (a : Call α) :
    accepts name a := by
  cases name with
  | foreign n =>
    rw [accepts,ite_eq_right (show n ≠ vector from fun h => by rw [needs,h] at off; simp at off)]
    trivial
  | body i =>
    have eq : test i = none := Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp off)
    rw [accepts,eq]
    trivial
def coins : List (Nat × Nat) := [
  (taus.id,1), (taus.id,2), (helper39.id,1), (helper39.id,2), (helper54.id,1), (helper54.id,2),
  (helper54.id,3), (helper54.id,4), (helper54.id,5), (helper54.id,6)]

def vectors : List (Nat × Nat) := [
  (packedVisits.id,3), (matrixPoint.id,1), (prefixed.id,22), (prefixed.id,23)]

def sumcheck : List (Nat × Nat) := [
  (packedRounds.id,4), (zeroRounds.id,3), (zeroRounds.id,4), (zeroRounds.id,5), (helper40.id,2),
  (zero.id,1), (checks.id,1), (hadamard.id,1), (relation.id,1)]

def callbacks : List (Nat × Nat) := [
  (knownLoop.id,1), (extractLoop.id,1), (rotationLoop.id,1), (knownStep.id,1),
  (extractStep.id,1), (rotationStep.id,1), (rotationStep.id,2)]

def coordinates : List (Nat × Nat) := [
  (accumulator.id,2), (accBind.id,4), (knownPoint.id,3), (direct.id,15), (key.id,6),
  (prefixed.id,14), (keyBatch.id,6), (fused.id,12)]

def handoffs : List (Nat × Nat) := [
  (handoff.id,1), (handoffs.id,1), (direct.id,22), (fused.id,15), (prefixed.id,20),
  (direct.id,16), (prefixed.id,13)]

def shapes : List (Nat × Nat) := [
  (monomial.id,3), (prefixMono.id,4), (direct.id,13), (key.id,9), (key.id,11), (fused.id,9),
  (prefixed.id,10), (keyBatch.id,10), (keyBatch.id,14)]

def parameters : List (Nat × Nat) := [
  (v16.id,12), (batch16.id,12), (general.id,12), (v17.id,2), (wired.id,2)]

def wrappers : List (Nat × Nat) := [
  (callReadyDirect.id,1), (callReadyBatch.id,1), (callReadyPrefix.id,1), (callReadyWired.id,1),
  (serveDirect.id,1), (serveBatch.id,2), (servePrefix.id,2), (serveWired.id,2)]

def detached : List (Nat × Nat) := [
  (callDirect.id,1), (callBatch.id,1), (callPrefix.id,1), (callWired.id,1)]

def routes : List (Nat × Nat) :=
  coins ++ vectors ++ sumcheck ++ callbacks ++ coordinates ++ handoffs ++ shapes ++
  parameters ++ wrappers ++ detached

def covered (i l : Nat) :=
  if needs ((library i).sites l).target then decide ((i,l) ∈ routes) else true

set_option maxHeartbeats 97000000 in
set_option maxRecDepth 65000 in
private theorem all : (List.range 183).all (fun i =>
    (letters (library i).plan).all (covered i)) = true := by decide +kernel

theorem coverage {D : Type} {es : List (Event D)} {e : Event D} (top : i < 183)
    (order : Follows (library i).plan es) (used : e ∈ es)
    (active : needs ((library i).sites e.letter).target = true) : (i,e.letter) ∈ routes := by
  have check := List.all_eq_true.mp (List.all_eq_true.mp all i (List.mem_range.mpr top))
    _ (occurs order _ used)
  rw [covered,ite_eq_left active] at check
  exact of_decide_eq_true check
/-- A proof for a group of method numbers and outgoing site numbers. -/
def Along (R : Nat → Nat → Prop) (sites : List (Nat × Nat)) : Prop :=
  ∀ p ∈ sites, R p.1 p.2

theorem Along.nil (R : Nat → Nat → Prop) : Along R [] :=
  fun _ h => nomatch h

theorem Along.cons {R : Nat → Nat → Prop} {rest : List (Nat × Nat)}
    {i l : Nat} (h : R i l) (more : Along R rest) : Along R ((i,l) :: rest) := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl|tail
  · exact h
  exact more p tail

theorem Along.append {R : Nat → Nat → Prop} {xs ys : List (Nat × Nat)}
    (h : Along R xs) (g : Along R ys) : Along R (xs ++ ys) := by
  intro p hp
  exact (List.mem_append.mp hp).elim (h p) (g p)
end
end FormalProof4FHE.HasteBoots.HayateRustWidths
