module
public import FormalProof4FHE.HasteBoots.HayateRustClassical

@[expose] public section
/-!
# A checked local and interprocedural discipline for mutable transcripts
-/
namespace FormalProof4FHE.HasteBoots.HayateRustLoans

open HayateRustFlow HayateRustCalls HayateRustRun HayateRustAtFrame
open HayateRustSource
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024


/-- `false` is the main transcript and `true` is its linked child.
An observer may inspect the main transcript while the child is live. -/
inductive Effect
  | keep
  | main
  | child
  | peek
  | openChild
  | closeChild
  | unavailable
  deriving DecidableEq, Repr

def Effect.step : Effect → Bool → Option Bool
  | .keep, b | .peek, b => some b
  | .main, false => some false
  | .child, true => some true
  | .openChild, false => some true
  | .closeChild, true => some false
  | _, _ => none

abbrev Ports := List (Nat × Bool)
abbrev Locations := List (Nat × Nat)

/-- The numbers on a port are MIR slot numbers. Zero is the result
and slot one is the first argument. The associated value identifies
which transcript the place contains, directly or through a borrow. -/
structure Use where
  effect : Effect
  ports : Ports

def transcript (name : String) (child : Bool) : Use :=
  if name = "helper::transcript::impl::fork_classical_extension" then
    ⟨.openChild,[(0,true),(1,false)]⟩
  else if name = "helper::transcript::impl::finish_classical_child" then
    ⟨.closeChild,[(1,false),(2,true)]⟩
  else if name = HayateRustClassical.observer then ⟨.peek,[(1,false)]⟩
  else if name = "helper::transcript::impl::get_challenge" then
    ⟨.child,[(1,true)]⟩
  else if name = "helper::transcript::impl::get_vec_challenge" then
    ⟨.main,[(1,false)]⟩
  else if name = "helper::transcript::impl::append_message" ||
      name = "helper::transcript::impl::get_challenge_bytes" then
    ⟨if child then .child else .main,[(1,child)]⟩
  else if name = "helper::transcript::impl::new_classical" ||
      name = "helper::transcript::impl::new_classical_atomic_ntt" ||
      name = "helper::transcript::impl::new_classical_atomic_phases" ||
      name = "helper::transcript::impl::new_classical_atomic_zerocheck" ||
      name = "helper::transcript::impl::new_classical_atomic_columns" then
    ⟨.main,[(0,false)]⟩
  else if name = "helper::transcript::impl::new_direct_extension" then
    ⟨.unavailable,[(0,true)]⟩
  else ⟨.keep,[]⟩

/-- A merged label may have several callsites with different loans.
Every occurrence must point to a compatible slot in the same frame. -/
structure Ledger where
  summary : Use
  locals : Nat → Option Bool
  transfers : Locations
  arguments : Nat → List Locations
  child : Nat → Bool

abbrev Book := Nat → Ledger

def useAt (b : Book) (i j : Nat) : Use :=
  match ((library i).sites j).target with
  | .body k => (b k).summary
  | .foreign name => transcript name ((b i).child j)

def bind (l : Ledger) (ports : Ports) (actual : Locations) : Bool :=
  actual.map Prod.fst == ports.map Prod.fst &&
    actual.all (fun p => ports.any fun t => p.1 == t.1 && l.locals p.2 == some t.2)

def faithful (l : Ledger) :=
  (l.summary.ports.all fun p => l.locals p.1 == some p.2) &&
  (l.transfers.all fun p => (l.locals p.1).isSome && l.locals p.1 == l.locals p.2)

def linked (b : Book) (i j : Nat) :=
  let places := (b i).arguments j
  !places.isEmpty && places.all (bind (b i) (useAt b i j).ports)

def allows (b : Book) (i j : Nat) (x y : Bool) :=
  linked b i j && (useAt b i j).effect.step x == some y

def scan (b : Book) (i : Nat) : Plan → Bool → Bool → Bool
  | [],x,y => x == y
  | p :: rest,x,y =>
    p.loop.all (fun j => allows b i j x x) &&
      [false,true].any (fun z =>
        p.must.all (fun j => allows b i j x z) && scan b i rest z y)

def sound (b : Book) (i : Nat) (plan : Plan) :=
  faithful (b i) && [false,true].all (fun x =>
    match (b i).summary.effect.step x with
    | none => true
    | some y => scan b i plan x y)

variable {α : Type} {plan : Plan} {b : Book} {i : Nat} {xs : List (Event α)} {x y : Bool}

/-- Every actual call carries the correct loan and starts with the
expected transcript active. -/
inductive Session (b : Book) (i : Nat) : Bool → List (Event α) → Bool → Prop
  | done (x : Bool) : Session b i x [] x
  | call {e : Event α} {es : List (Event α)} {x t y : Bool}
      (loan : linked b i e.letter = true)
      (step : (useAt b i e.letter).effect.step x = some t)
      (tail : Session b i t es y) :
      Session b i x (e :: es) y

theorem session (h : Follows plan xs) (pass : scan b i plan x y = true) :
    Session b i x xs y := by
  induction h generalizing x with
  | nil =>
    obtain rfl := beq_iff_eq.mp pass
    exact .done _
  | repeatCall data mem _ ih =>
    have step := List.all_eq_true.mp (Bool.and_eq_true_iff.mp pass).1 _ mem
    obtain ⟨ok,eq⟩ := Bool.and_eq_true_iff.mp step
    exact .call ok (beq_iff_eq.mp eq) (ih pass)
  | advance data mem _ ih =>
    obtain ⟨z,_,middle⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp pass).2
    obtain ⟨allowed,rest⟩ := Bool.and_eq_true_iff.mp middle
    obtain ⟨ok,eq⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp allowed _ mem)
    exact .call ok (beq_iff_eq.mp eq) (ih rest)

theorem tracked (ok : sound b i plan = true) (h : Follows plan xs)
    (run : (b i).summary.effect.step x = some y) : Session b i x xs y := by
  have used := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 x (by cases x <;> simp)
  rw [run] at used
  exact session h used
theorem applied {j localSlot position : Nat} {places : Locations}
    (ok : linked b i j = true) (site : places ∈ (b i).arguments j)
    (slot : (position,localSlot) ∈ places) :
    ∃ child, (position,child) ∈ (useAt b i j).ports ∧ (b i).locals localSlot = some child := by
  have wired := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 _ site
  have pair := List.all_eq_true.mp (Bool.and_eq_true_iff.mp wired).2 _ slot
  obtain ⟨⟨p,v⟩,mem,good⟩ := List.any_eq_true.mp pair
  obtain ⟨rfl,hit⟩ := (by simpa using good :
    position = p ∧ (b i).locals localSlot = some v)
  exact ⟨v,mem,hit⟩

theorem assigned {l r : Nat} (ok : sound b i plan = true)
    (transfer : (l,r) ∈ (b i).transfers) :
    ∃ child, (b i).locals l = some child ∧ (b i).locals r = some child := by
  have yes := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2
  have result : ((b i).locals l).isSome ∧ (b i).locals l = (b i).locals r := by
    simpa using List.all_eq_true.mp yes _ transfer
  obtain ⟨v,hit⟩ := Option.isSome_iff_exists.mp result.1
  exact ⟨v,hit,result.2.symm.trans hit⟩
/-- The table has a default body beyond its extracted keys. Transport
the checked result by the equality of the two lookups, without reducing
a dynamic method index inside the plan scan. -/
theorem equivalent {j : Nat} (eq : b i = b j) (fn : library i = library j) :
    sound b i plan = sound b j plan := by
  have hit : useAt b i = useAt b j := by
    funext n
    unfold useAt
    rw [eq,fn]
  have same : allows b i = allows b j := by
    funext l a z
    unfold allows linked
    rw [eq,hit]
  have holds : scan b i plan = scan b j plan := by
    induction plan with
    | nil => rfl
    | cons head rest ih =>
      funext a z
      rw [scan,scan,same,ih]
  unfold sound
  rw [eq,holds]
end
end FormalProof4FHE.HasteBoots.HayateRustLoans
