module
public import FormalProof4FHE.HasteBoots.HayateRustBootstrap
public import FormalProof4FHE.HasteBoots.HayateRustSuccessors

@[expose] public section
/-!
# Unique construction and first use of the transcript in release frames
-/
namespace FormalProof4FHE.HasteBoots.HayateRustOrigin

open HayateRustFlow HayateRustCalls HayateRustRun HayateRustAtFrame
open HayateRustSource HayateRustBootstrap
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {α S : Type} {es : List (Line α S)} {model : Model α} {a : Call α}
    {i : Nat} {x y : S} {invoke : HayateRustOperands.Invoke α S}
inductive Effect
  | quiet
  | creates
  | reads
  | excluded
  deriving DecidableEq, Repr

def Effect.step : Effect → Bool → Option Bool
  | .quiet, active => some active
  | .creates, false | .reads, true => some true
  | _, _ => none

/-- The five typed front ends, the prepared wrappers and their example
callers delegate the unique constructor. Profile hashing can also occur
before the byte accumulator has been initialized. -/
def entryPoint (i : Nat) : Bool :=
  i ≤ general.id || callReadyDirect.id ≤ i || i == trustedParent.id ||
    (callDirect.id ≤ i && i ≤ callWired.id)

def method (i : Nat) : Effect :=
  if entryPoint i then .creates
  else if i = profileHash.id then .quiet else .reads

def kind : String → Option Nat
  | "helper::transcript::impl::new_classical" => some 1
  | "helper::transcript::impl::new_classical_atomic_ntt" => some 2
  | "helper::transcript::impl::new_classical_atomic_phases" => some 3
  | "helper::transcript::impl::new_classical_atomic_zerocheck" => some 4
  | "helper::transcript::impl::new_classical_atomic_columns" => some 5
  | _ => none

def external (name : String) : Effect :=
  if name = build then .creates
  else match kind name with
    | some _ => .excluded
    | none =>
      if (HayateRustLoans.transcript name false).ports.isEmpty then .quiet else .reads

def behavior : Target → Effect
  | .foreign n => external n
  | .body j => method j

def call (fn : Body) (j : Nat) := behavior (fn.sites j).target

def scan (fn : Body) : Plan → Bool → Bool → Bool
  | [],x,y => x == y
  | p :: rest,x,y =>
    p.loop.all (fun j => (call fn j).step x == some x) &&
      [false,true].any (fun z =>
        p.must.all (fun j => (call fn j).step x == some z) && scan fn rest z y)

def plan (i : Nat) :=
  if i = trustedParent.id then trustedParent.columnsPlan else (library i).plan

def sound (fn : Body) (effect : Effect) (ps : Plan) :=
  [false,true].all (fun x =>
    match effect.step x with
    | none => true
    | some y => scan fn ps x y)

variable {fn : Body} {ps : Plan} {u v : Bool}

/-- No mutation or observation before construction. Once the transcript
is available, no method may silently replace it with a new one. -/
inductive Session (fn : Body) : Bool → List (Event α) → Bool → Prop
  | done (x : Bool) : Session fn x [] x
  | visit {e : Event α} {es : List (Event α)} {x t y : Bool}
      (step : (call fn e.letter).step x = some t)
      (tail : Session fn t es y) : Session fn x (e :: es) y

theorem session {xs : List (Event α)} (h : Follows ps xs) (pass : scan fn ps u v = true) :
    Session fn u xs v := by
  induction h generalizing u with
  | nil =>
    obtain rfl := beq_iff_eq.mp pass
    exact .done _
  | repeatCall data mem _ ih =>
    have step := List.all_eq_true.mp (Bool.and_eq_true_iff.mp pass).1 _ mem
    exact .visit (beq_iff_eq.mp step) (ih pass)
  | advance data mem _ ih =>
    obtain ⟨z,_,middle⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp pass).2
    obtain ⟨allowed,rest⟩ := Bool.and_eq_true_iff.mp middle
    exact .visit (beq_iff_eq.mp (List.all_eq_true.mp allowed _ mem)) (ih rest)

def Current (i : Nat) (a : Call α) :=
  i = trustedParent.id → (a.arg 0).get 0 = .word 5

theorem order (h : Facts model invoke i a x y es) (profile : Current i a) :
    Follows (plan i) es := by
  unfold plan
  split
  next e =>
    subst i
    have v := profile rfl
    obtain ⟨_,used,_⟩ := h.active
    apply trustedParent.columnsOrder
    refine accepts_narrow (tests := trustedParent.guards) ?_ used
    intro g _ enabled
    unfold trustedParent.columnsMode
    split
    next eq =>
      rw [eq] at enabled
      change g.admits ((a.arg 0).get 0).tag = true at enabled
      rw [v] at enabled
      exact enabled
    rfl
  exact h.order
end
end FormalProof4FHE.HasteBoots.HayateRustOrigin
