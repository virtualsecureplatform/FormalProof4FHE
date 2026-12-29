module
public import FormalProof4FHE.HasteBoots.HayateRustLocals

@[expose] public section
/-!
# Assignment origins along normal Rust paths
-/
namespace FormalProof4FHE.HasteBoots.HayateRustAssignments

open HayateRustMir HayateRustCalls HayateRustLocals
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {α : Type} {a : Call α} {model : Model α} {r : Local α}

/-- These three projections distinguish the two destinations of the only
    switches which select different observed definitions. -/
inductive Split
  | plain
  | beep
  | lookup
  | count
  deriving DecidableEq

def Split.key : Split → Expr
  | .plain => .size 0
  | .beep | .lookup => .arg 6
  | .count => .ret 4

def Split.tag : Split → Nat
  | .beep => 0
  | _ => 1

def Split.active (s : Split) (model : Model α) (a : Call α) (r : Local α) : Bool :=
  (eval model a r s.key).tag == s.tag

/-- Specialize only the constructors used above a join. Any other form
    remains literal and is checked against the assignment unmodified. -/
def reduce (s : Split) (b : Bool) : Expr → Expr
  | .select c t e =>
    if s.tag = 1 ∧ c = s.key then (if b then t else e) else .select c t e
  | .field i x => .field i (reduce s b x)
  | .add x y => .add (reduce s b x) (reduce s b y)
  | .pair x y => .pair (reduce s b x) (reduce s b y)
  | .prepend x y => .prepend (reduce s b x) (reduce s b y)
  | .result x => .result (reduce s b x)
  | e => e
variable {s : Split} {b : Bool}

theorem selected (active : s.active model a r = b) (e : Expr) :
    eval model a r (reduce s b e) = eval model a r e := by
  subst b
  induction e <;> try rfl
  case select c t e =>
    rw [reduce]
    split
    next h =>
      rw [h.2,eval,Split.active,h.1]
      simp only [beq_iff_eq]
      split <;> rfl
    · rfl
  case field i x ih => rw [reduce,eval,ih,eval]
  case add x y ih ih' => rw [reduce,eval,ih,ih',eval]
  case pair x y ih ih' => rw [reduce,eval,ih,ih',eval]
  case prepend x y ih ih' => rw [reduce,eval,ih,ih',eval]
  case result x ih => exact ih

def adjust (s : Split) (b : Bool) : Expr → Expr
  | .zeroResult x => if s = .beep ∧ b = false then .zeroResult .hole else .zeroResult x
  | .field d x => .field d (reduce s b x)
  | .add x y => .add (reduce s b x) (reduce s b y)
  | .result x => .result (reduce s b x)
  | x => x

theorem arguments {c : Call α} {i : Nat} {xs : List Expr}
    (active : s.active model a r = b)
    (h : inputs model a r c i (xs.map (adjust s b))) :
    inputs model a r c i xs := by
  induction xs generalizing i with
  | nil => trivial
  | cons e es ih =>
    cases e <;> simp only [List.map_cons,adjust] at h
    case zeroResult x =>
      split at h
      next cond =>
        refine ⟨?_,ih h.2⟩
        intro zero
        rw [cond.1,cond.2,Split.active,Split.key,Split.tag,eval,zero] at active
        cases active
      · exact ⟨h.1,ih h.2⟩
    case hole => exact ih h
    all_goals
      simp only [inputs] at h ⊢
      exact ⟨by simpa only [eval,selected active] using h.1,ih h.2⟩
/-- Each write records the instruction position in a Rust basic block.
    Shared data and moves use local numbers until the write executes.
    A missing entry forgets the destination. -/
structure Program where
  inputs : List Nat
  write : Nat → Nat → Option Term
  operands : Nat → List Term
  probe : Nat → Term

abbrev Locals := Nat → Option Expr

def start (p : Program) : Locals :=
  fun d => if d ∈ p.inputs then some (.arg (d-1)) else none

def visible (f : Locals) : File := fun d => (f d).getD .hole

def dependencies : Term → List Nat
  | .reg d => [d]
  | .field _ t | .less t _ | .unary _ t => dependencies t
  | .binary _ x y => dependencies x ++ dependencies y
  | .select c x y => dependencies c ++ dependencies x ++ dependencies y
  | _ => []

def initialized (f : Locals) (t : Term) :=
  ∀ d ∈ dependencies t, (f d).isSome = true

def expression (f : Locals) (t : Term) : Option Expr :=
  if initialized f t then some (resolve (visible f) t) else none

def output : Instruction → Option Nat
  | .put d _ | .invoke _ d _ _ => some d
  | _ => none

/-- A fresh storage slot, an untracked assignment or a computation that
    reads an unknown dependency all erase the previous local origin. -/
def update (op : Instruction) (v : Option Term) (f : Locals) : Locals :=
  match output op with
  | none => f
  | some d => fun j => if j = d then v.bind (expression f) else f j

def Represents (f : Locals) (sol : File) :=
  ∀ d v, f d = some v → sol d = v

variable {f : Locals} {sol : File} {p : Program} {op : Instruction} {v : Option Term}

theorem resolved (agree : Represents f sol) (t : Term) (ok : initialized f t) :
    resolve (visible f) t = resolve sol t := by
  induction t <;> try rfl
  case reg i =>
    have valid := ok i List.mem_cons_self
    obtain ⟨e,h⟩ := Option.isSome_iff_exists.mp valid
    simp only [resolve,visible,h,Option.getD_some,agree _ _ h]
  case field _ _ ih => rw [resolve,ih ok,resolve]
  case less _ _ ih => rw [resolve,ih ok,resolve]
  case unary _ _ ih => rw [resolve,ih ok,resolve]
  case binary _ _ _ x y =>
    rw [resolve,x (fun i h => ok i (List.mem_append_left _ h)),
      y (fun i h => ok i (List.mem_append_right _ h)),resolve]
  case select _ _ _ c x y =>
    rw [resolve,c (fun i h => ok i (List.mem_append_left _ (List.mem_append_left _ h))),
      x (fun i h => ok i (List.mem_append_left _ (List.mem_append_right _ h))),
      y (fun i h => ok i (List.mem_append_right _ h)),resolve]

def starts (p : Program) (sol : File) :=
  p.inputs.all fun d => decide (sol d = .arg (d-1))

theorem begin_ok (ok : starts p sol = true) : Represents (start p) sol := by
  intro d e h
  unfold start at h
  split at h
  next yes =>
    cases h
    exact of_decide_eq_true (List.all_eq_true.mp ok d yes)
  · cases h

def assigned (sol : File) (op : Instruction) (v : Option Term) :=
  match output op, v with
  | some d, some t => decide (resolve sol t = sol d)
  | _, _ => true

theorem updated (agree : Represents f sol) (checked : assigned sol op v = true) :
    Represents (update op v f) sol := by
  intro i x hx
  unfold update at hx
  cases ho : output op with
  | none => rw [ho] at hx;exact agree _ _ hx
  | some d =>
    rw [ho] at hx
    dsimp only at hx
    split at hx
    next eq =>
      subst i
      obtain ⟨t,ht,read⟩ := Option.bind_eq_some_iff.mp hx
      subst v
      unfold assigned at checked
      rw [ho] at checked
      have eq : resolve sol t = sol d := of_decide_eq_true checked
      unfold expression at read
      split at read
      next valid =>
        cases read
        exact eq.symm.trans (resolved agree _ valid).symm
      · cases read
    · exact agree _ _ hx
/-- A return marker on the BEEP helper reports its return value only for
    the zero-round invocation. Other calls are observed for control only. -/
def mask (mute : Bool) : Term → Term
  | .unary .zeroResult v => if mute then .unary .zeroResult .opaque else .unary .zeroResult v
  | v => v

def readArgs (p : Program) (a : Call α) (ref : SiteRef) :=
  (p.operands ref.point).map (mask ((a.arg 6).tag != 0))

def Reads (p : Program) (model : Model α) (a : Call α) (r : Local α)
    (f : Locals) (ref : SiteRef) (c : Call α) :=
  (∀ t ∈ readArgs p a ref, initialized f t) ∧
  inputs model a r c 0 ((readArgs p a ref).map (resolve (visible f)))

def Taken (p : Program) (model : Model α) (a : Call α) (r : Local α)
    (f : Locals) (g : Guard) :=
  initialized f (p.probe g.src) ∧
  g.admits (eval model a r (resolve (visible f) (p.probe g.src))).tag = true

/-- A proposed origin table is used only in the checker. Neither storage
    updates nor runtime reads receive this table. -/
def solution (s : Split) (b : Bool) (table : File) : File :=
  fun d => reduce s b (table d)

def coherent (p : Program) (q : Equations) (table : File) (s : Split) (b : Bool) (ref : SiteRef) :=
  let expected := (q.operands ref).map (adjust s b)
  let fits := fun mute => decide
    (((p.operands ref.point).map (mask mute)).map (resolve (solution s b table)) = expected)
  if s = .beep then fits (!b) else fits false && fits true

def applies (p : Program) (q : Equations) (table : File) (s : Split) (b : Bool) (g : Guard) :=
  decide (resolve (solution s b table) (p.probe g.src) = q.probe g) &&
    decide (q.probe g = g.expr)

variable {q : Equations} {table : File} {ref : SiteRef} {c : Call α} {g : Guard}

theorem supplied (active : s.active model a r = b)
    (agree : Represents f (solution s b table)) (cert : coherent p q table s b ref = true)
    (h : Reads p model a r f ref c) :
    inputs model a r c 0 (q.operands ref) := by
  apply arguments active
  have final : (readArgs p a ref).map (resolve (solution s b table)) =
      (q.operands ref).map (adjust s b) := by
    unfold coherent at cert
    dsimp only at cert
    split at cert
    next beep =>
      have mute : ((a.arg 6).tag != 0) = !b := by
        rw [← active,beep,Split.active,Split.tag,Split.key,eval]
        rfl
      rw [readArgs,mute]
      exact of_decide_eq_true cert
    · rw [readArgs]
      cases ((a.arg 6).tag != 0)
      · exact of_decide_eq_true (Bool.and_eq_true_iff.mp cert).1
      · exact of_decide_eq_true (Bool.and_eq_true_iff.mp cert).2
  rw [← final,← List.map_congr_left (fun t ht => resolved agree t (h.1 t ht))]
  exact h.2

theorem tested (agree : Represents f (solution s b table)) (cert : applies p q table s b g = true)
    (h : Taken p model a r f g) :
    g.admits (eval model a r (q.probe g)).tag = true ∧
    g.admits (eval model a r g.expr).tag = true := by
  obtain ⟨eq,same⟩ := Bool.and_eq_true_iff.mp cert
  have used := h.2
  rw [resolved agree _ h.1,of_decide_eq_true eq] at used
  rw [← of_decide_eq_true same]
  exact ⟨used,used⟩
end
end FormalProof4FHE.HasteBoots.HayateRustAssignments
