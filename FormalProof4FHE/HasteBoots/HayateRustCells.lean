module
public import FormalProof4FHE.HasteBoots.HayateRustSnapshots

@[expose] public section
/-!
# Register computations on values
-/
namespace FormalProof4FHE.HasteBoots.HayateRustCells

open HayateRustMir HayateRustCalls HayateRustLocals HayateRustAssignments
open HayateRustRun HayateRustOperands HayateRustDataFlow
open HayateRustAvailable (Log)
open HayateRustSnapshots
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {α S : Type} {model : Model α} {a c : Call α} {m : Method}
    {p : HayateRustAssignments.Program} {pc dst bits n : Nat} {f : Locals}
    {j l : Journal α} {ref : SiteRef} {x y : S} {ts : Log α S} {invoke : Invoke α S}
/-- An ordinary scalar or tuple holds its computed value. A few
    operands are partial observations, including a field generator
    modulo its prime and the parameter of a deferred oracle. They are
    retained as explicit operand kinds until the use site. -/
inductive Cell (α : Type)
  | plain (v : Value α)
  | hole
  | pair (x y : Cell α)
  | prepend (x xs : Cell α)
  | present (x : Cell α)
  | generator (p : Value α) (i : Nat)
  | firstOracle (par : Value α)
  | result (v : Value α)
  | zeroResult (v : Value α)

def Cell.value : Cell α → Value α
  | .plain v | .result v | .zeroResult v => v
  | .hole | .generator .. | .firstOracle _ => .fields []
  | .pair x y => .fields [x.value,y.value]
  | .prepend x xs =>
    match xs.value with
    | .fields ys => .fields (x.value :: ys)
    | _ => .fields []
  | .present x => .flag (x.value.tag == 1)

def Cell.project : Nat → Cell α → Cell α
  | 0, .pair x _ | 0, .prepend x _ => x
  | 1, .pair _ y => y
  | i+1, .prepend _ tail => Cell.project i tail
  | i, v => .plain (v.value.get i)

def Cell.unary (x : Cell α) : Unary → Cell α
  | .shared | .deref | .payload | .discriminant | .widen | .slice | .range
  | .ok | .mapErr | .inspect | .branch | .orElse => x
  | .length => .plain (.word x.value.len)
  | .someValue => .plain (.variant 1 [x.value])
  | .present => .present x
  | .liftFlag => match x with | .present opt => opt | _ => .hole
  | .lifted => .plain (x.value.get 7)
  | .liftPayload => .plain ((x.value.get 0).get 2)
  | .roundCount => .plain (.word (x.value.get 2).len)
  | .logTwo | .checkedLog => .plain (.word x.value.num.log2)
  | .rounded =>
    let n := x.value.num
    .plain (.word (if n ≤ 1 then 1 else 2 ^ ((n - 1).log2 + 1) % 2^64))
  | .positive => .plain (.flag (x.value.num != 0))
  | .u32 => .plain (.word (x.value.num % 2^32))
  | .result => .result x.value
  | .zeroResult => .zeroResult x.value
  | .firstOracle => .firstOracle x.value

def Cell.binary (x y : Cell α) : Binary → Cell α
  | .add | .checkedAdd => .plain (.word ((x.value.num + y.value.num) % 2^64))
  | .mul => .plain (.word ((x.value.num * y.value.num) % 2^64))
  | .quotient => .plain (.word (x.value.num / y.value.num))
  | .sub => .plain (.word (wrappingSub x.value.num y.value.num))
  | .shl => .plain (.word (wrappingShift x.value.num y.value.num))
  | .saturated => .plain (.word (x.value.num - y.value.num))
  | .unequal => .plain (.flag (x.value.num != y.value.num))
  | .ge => .plain (.flag (decide (x.value.num ≥ y.value.num)))
  | .idx | .index => .plain (x.value.get y.value.num)
  | .remaining => .plain (.word (remainingVars x.value y.value.num))
  | .generator => .generator x.value y.value.num
  | .width => .plain (.word (domainBits x.value y.value.num))
  | .pair => .pair x y
  | .prepend => .prepend x y
  | .common => .hole

abbrev Bank (α : Type) := Nat → Option (Cell α)

/-- Read the local register bank. A return reference always uses the
    immediate result register. No table of past calls is consulted. -/
def compute (model : Model α) (a : Call α) (bank : Bank α) (returned : Value α) :
    Term → Cell α
  | .opaque | .select .. => .hole
  | .arg i => .plain (a.arg i)
  | .ret _ => .plain returned
  | .reg d => (bank d).getD .hole
  | .field i t => Cell.project i (compute model a bank returned t)
  | .size n => .plain (.word n)
  | .flag b => .plain (.flag b)
  | .bytes v => .plain (.bytes v)
  | .named s => .plain (model.named s)
  | .empty => .plain (.fields [])
  | .absent => .plain (.variant 0 [])
  | .less x n => .plain (.flag (decide (n-1 ≥ (compute model a bank returned x).value.num)))
  | .unary op x => (compute model a bank returned x).unary op
  | .binary op x y =>
    Cell.binary (compute model a bank returned x) (compute model a bank returned y) op

def Cell.supplied (a c : Call α) (i : Nat) : Cell α → Prop
  | .hole => True
  | .generator p k => Generator p k (c.arg i)
  | .firstOracle par => ((c.arg i).get 0).get 0 = par
  | .result v => a.out = v
  | .zeroResult v => a.arg 6 = .word 0 → a.out = v
  | x => c.arg i = x.value

def Supplies (a c : Call α) : Nat → List (Cell α) → Prop
  | _, [] => True
  | i, x :: xs => x.supplied a c i ∧ Supplies a c (i+1) xs
/-! ## Correspondence with the symbolic local origins -/

def realize (model : Model α) (a : Call α) (r : Local α) : Expr → Cell α
  | .hole => .hole
  | .pair x y => .pair (realize model a r x) (realize model a r y)
  | .prepend x xs => .prepend (realize model a r x) (realize model a r xs)
  | .present x => .present (realize model a r x)
  | .generator p i => .generator (eval model a r p) (eval model a r i).num
  | .firstOracle par => .firstOracle (eval model a r par)
  | .result x => .result (eval model a r x)
  | .zeroResult x => .zeroResult (eval model a r x)
  | e => .plain (eval model a r e)

variable {r : Local α} {bank : Bank α} {returned : Value α}

theorem actual (e : Expr) :
    (realize model a r e).value = eval model a r e := by
  induction e <;> try rfl
  all_goals simp only [realize,Cell.value,eval, *]
  case prepend x xs _ _ => cases eval model a r xs <;> rfl

theorem projected (i : Nat) (e : Expr) :
    Cell.project i (realize model a r e) = realize model a r (project i e) := by
  induction i generalizing e with
  | zero =>
    cases e <;> try rfl
    all_goals simp only [realize,Cell.project,project,eval,Cell.value,actual]
  | succ i ih =>
    cases e
    case pair x y =>
      cases i
      · rfl
      · simp only [realize,Cell.project,project,eval,Cell.value,actual]
    case prepend x xs => cases i <;> exact ih xs
    all_goals simp only [realize,Cell.project,project,eval,Cell.value,actual]

theorem single (op : Unary) (e : Expr) :
    (realize model a r e).unary op = realize model a r (op.apply e) := by
  cases op
  case liftFlag => cases e <;> rfl
  all_goals simp only [Cell.unary,Unary.apply,realize,actual,eval] <;> rfl

theorem double (op : Binary) (e g : Expr) (ok : op ≠ .common) :
    Cell.binary (realize model a r e) (realize model a r g) op =
      realize model a r (op.apply e g) := by
  cases op
  case common => exact absurd rfl ok
  case index =>
    rw [Cell.binary,actual,actual]
    cases g <;> rfl
  all_goals simp only [Cell.binary,Binary.apply,realize,actual,eval]

theorem supplied {es : List Expr}
    (h : Supplies a c n (es.map (realize model a r))) :
    inputs model a r c n es := by
  induction es generalizing n with
  | nil => trivial
  | cons e es ih =>
    obtain ⟨first,rest⟩ := h
    have tail := ih rest
    cases e <;> simp only [realize,Cell.supplied,Cell.value,actual] at first
    case hole => exact tail
    all_goals exact ⟨first,tail⟩
def concretize (model : Model α) (a : Call α) (r : Local α) (f : Locals) : Bank α :=
  fun d => (f d).map (realize model a r)

theorem computed {t : Term} (ok : simple t = true) :
    compute model a (concretize model a r f) returned t =
      realize model a r (resolve (visible f) t) := by
  induction t <;> try rfl
  case reg i =>
    rw [compute,resolve,visible,concretize]
    cases f i <;> rfl
  case ret | select => cases ok
  case field i t ih => rw [compute,ih ok,projected,resolve]
  case less x n ih => rw [compute,ih ok,actual]; rfl
  case unary op x ih => rw [compute,ih ok,single,resolve]
  case binary op x y ix iy =>
    have good : op ≠ .common := by intro h; subst op; cases ok
    have ready : simple x && simple y := by cases op <;> first | exact ok | cases ok
    obtain ⟨a₁,a₂⟩ := Bool.and_eq_true_iff.mp ready
    rw [compute,ix a₁,iy a₂,double _ _ _ good,resolve]

theorem mask_ok (mute : Bool) {t : Term} (ok : simple t = true) :
    simple (mask mute t) = true := by
  cases t <;> try exact ok
  case unary op x =>
    cases op <;> try exact ok
    cases mute
    · exact ok
    · rfl

theorem arguments (ok : okArgs p ref = true)
    (h : Supplies a c 0 ((readArgs p a ref).map
      (compute model a (concretize model a r f) returned))) :
    inputs model a r c 0 ((readArgs p a ref).map (resolve (visible f))) := by
  apply supplied
  rw [List.map_map]
  have eq : (readArgs p a ref).map (compute model a (concretize model a r f) returned) =
      (readArgs p a ref).map (realize model a r ∘ resolve (visible f)) := by
    apply List.map_congr_left
    intro t ht
    obtain ⟨x,mem,eq⟩ := List.mem_map.mp ht
    subst t
    exact computed (mask_ok _ (List.all_eq_true.mp ok _ mem))
  rwa [← eq]
end
end FormalProof4FHE.HasteBoots.HayateRustCells
