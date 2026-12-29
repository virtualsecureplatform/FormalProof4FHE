module
public import FormalProof4FHE.HasteBoots.HayateRustFlow

@[expose] public section
/-!
# Calls between extracted verifier bodies

Struct and tuple fields are numbered from zero. Shared references and
slices have their extensional values. A hole leaves an argument free.
The local return map is used only for single, non-looping sites.

Calls to registered bodies require nested return derivations.
The local method interpretation applies at all calls, including
those with an extracted arithmetic or transcript body. A path contains
no assumption about order, mandatory calls or success of unchecked
results.
-/
namespace FormalProof4FHE.HasteBoots.HayateRustCalls

open HayateRustFlow

inductive Value (α : Type) where
  | atom (item : α)
  | word (n : Nat)
  | flag (b : Bool)
  | bytes (bs : List Nat)
  | variant (tag : Nat) (items : List (Value α))
  | fields (items : List (Value α))

variable {α : Type}

def Value.get (v : Value α) (i : Nat) : Value α :=
  match v with
  | .fields xs | .variant _ xs => xs[i]?.getD (.fields [])
  | _ => .fields []

def Value.len : Value α → Nat
  | .fields xs => xs.length
  | .bytes xs => xs.length
  | _ => 0

def Value.num : Value α → Nat
  | .word n => n
  | _ => 0

def Value.tag : Value α → Nat
  | .variant tag _ => tag
  | .flag b => b.toNat
  | .word n => n
  | _ => 0

structure Call (α : Type) where
  arg : Nat → Value α
  out : Value α
  info : α

structure Model (α : Type) where
  named : String → Value α
  primitive : String → Call α → Prop

inductive Expr where
  | hole
  | empty
  | absent
  | someValue (v : Expr)
  | present (v : Expr)
  | arg (i : Nat)
  | ret (i : Nat)
  | field (i : Nat) (base : Expr)
  | length (base : Expr)
  | named (path : String)
  | size (n : Nat)
  | flag (b : Bool)
  | bytes (bs : List Nat)
  | add (x y : Expr)
  | mul (x y : Expr)
  | quotient (x y : Expr)
  | firstOracle (par : Expr)
  | sub (x y : Expr)
  | shl (x y : Expr)
  | idx (x y : Expr)
  | width (p i : Expr)
  | remaining (p i : Expr)
  | generator (p i : Expr)
  | pair (x y : Expr)
  | prepend (x xs : Expr)
  | saturated (x y : Expr)
  | unequal (x y : Expr)
  | ge (x y : Expr)
  | result (x : Expr)
  | zeroResult (x : Expr)
  | logTwo (x : Expr)
  | rounded (x : Expr)
  | select (cond yes no : Expr)
  | u32 (x : Expr)
  deriving Repr

abbrev Local (α : Type) := Nat → Value α

variable (m : Model α) (a : Call α) (r : Local α)

/-- The three pure domain-size methods in WHIR, specialized to usize.
The extraction pins the field order, prefix sum and ilog2 expression. -/
def domainBits (p : Value α) (i : Nat) : Nat :=
  let initial := 2 ^ ((p.get 0).num % 64) * (p.get 1).num % 2^64
  let shift := match p.get 3 with
    | .fields xs => ((xs.take i).map Value.num).sum
    | _ => 0
  Nat.log2 (initial >>> (shift % 64))

def wrappingSub (x y : Nat) := (2^64 + x - y) % 2^64

def wrappingShift (x y : Nat) := (x <<< (y % 64)) % 2^64

/-- The pure prefix sums are only used on the validated public schedule. -/
def prefixSum (v : Value α) (n : Nat) :=
  match v with
  | .fields xs => ((xs.take n).map Value.num).sum
  | _ => 0

def remainingVars (p : Value α) (i : Nat) :=
  wrappingSub (p.get 0).num (prefixSum (p.get 2) i)

/-- The generator is used as a field element. Both lazy representatives
of the same Goldilocks value induce the same operand relation. -/
def Generator (p : Value α) (i : Nat) (v : Value α) :=
  v.num % 18446744069414584321 =
    ((p.get 6).num ^ (2^(prefixSum (p.get 3) i))) % 18446744069414584321

def eval : Expr → Value α
  | .hole | .empty => .fields []
  | .absent => .variant 0 []
  | .someValue v => .variant 1 [eval v]
  | .present v => .flag ((eval v).tag == 1)
  | .arg i => a.arg i
  | .ret i => r i
  | .field i base => (eval base).get i
  | .length base => .word (eval base).len
  | .named path => m.named path
  | .size n => .word n
  | .flag b => .flag b
  | .bytes bs => .bytes bs
  | .add x y => .word (((eval x).num + (eval y).num) % 2^64)
  | .mul x y => .word (((eval x).num * (eval y).num) % 2^64)
  | .u32 x => .word ((eval x).num % 2^32)
  | .quotient x y => .word ((eval x).num / (eval y).num)
  | .firstOracle _ => .fields []
  | .sub x y => .word (wrappingSub (eval x).num (eval y).num)
  | .shl x y => .word (wrappingShift (eval x).num (eval y).num)
  | .idx x y => (eval x).get (eval y).num
  | .remaining p i => .word (remainingVars (eval p) (eval i).num)
  | .generator _ _ => .fields []
  | .width p i => .word (domainBits (eval p) (eval i).num)
  | .pair x y => .fields [eval x,eval y]
  | .prepend x xs =>
    match eval xs with
    | .fields ys => .fields (eval x :: ys)
    | _ => .fields []
  | .saturated x y => .word ((eval x).num - (eval y).num)
  | .unequal x y => .flag ((eval x).num != (eval y).num)
  | .ge x y => .flag (decide ((eval x).num ≥ (eval y).num))
  | .logTwo x => .word (eval x).num.log2
  | .rounded x =>
    let n := (eval x).num
    .word (if n ≤ 1 then 1 else 2 ^ ((n - 1).log2 + 1) % 2^64)
  | .result x | .zeroResult x => eval x
  | .select cond yes no => if (eval cond).tag = 1 then eval yes else eval no

inductive Target where
  | body (id : Nat)
  | foreign (name : String)
  deriving Repr

structure Site where
  target : Target
  once : Bool
  equal : Bool
  operands : List (List Expr)
  deriving Repr

def inputs (c : Call α) : Nat → List Expr → Prop
  | _, [] => True
  | i, .result x :: xs => a.out = eval m a r x ∧ inputs c (i+1) xs
  | i, .zeroResult x :: xs => (a.arg 6 = .word 0 → a.out = eval m a r x) ∧ inputs c (i+1) xs
  | i, .generator p j :: xs =>
    Generator (eval m a r p) (eval m a r j).num (c.arg i) ∧ inputs c (i+1) xs
  | i, .firstOracle par :: xs =>
    ((c.arg i).get 0).get 0 = eval m a r par ∧ inputs c (i+1) xs
  | i, .hole :: xs => inputs c (i+1) xs
  | i, x :: xs => c.arg i = eval m a r x ∧ inputs c (i+1) xs

def alternatives (c : Call α) : List (List Expr) → Prop
  | [] => False
  | [xs] => inputs m a r c 0 xs
  | xs :: ys => inputs m a r c 0 xs ∨ alternatives c ys

def Bound (s : Site) (l : Nat) (c : Call α) : Prop :=
  (if s.once then r l = c.out else True) ∧
  (if s.equal then c.arg 0 = c.arg 1 else True) ∧
  alternatives m a r c s.operands


/-- Tests on immutable operands. Conditions with a common operand use
the same value at every occurrence, including occurrences after a join. -/
structure Guard where
  src : Nat
  dst : Nat
  expr : Expr
  positive : Bool
  tags : List Nat
  deriving Repr

def Guard.admits (g : Guard) (n : Nat) : Bool :=
  g.tags.contains n == g.positive

def Guard.applies (g : Guard) (e : Edge) : Bool :=
  g.src == e.src && g.dst == e.dst

def narrow (code : Graph) (tests : List Guard) (onGuard : Guard → Bool) : Graph :=
  code.filter fun e => tests.all fun g => !g.applies e || onGuard g

theorem widen {g h : Graph} (sub : ∀ e ∈ g, e ∈ h)
    {p : Nat} {s : Store} {t : List (Event α)} (run : Path g p s t) : Path h p s t := by
  induction run with
  | halt => exact .halt _
  | step b x mem enabled _ ih => exact .step b x (sub _ mem) enabled ih

theorem accepts_widen {g h : Graph} (sub : ∀ e ∈ g, e ∈ h)
    {t : List (Event α)} (run : Accepts g t) : Accepts h t := by
  obtain ⟨s,rn⟩ := run
  exact ⟨s,widen sub rn⟩

theorem accepts_narrow {g : Graph} {tests : List Guard} {f h : Guard → Bool}
    (imp : ∀ b ∈ tests, f b = true → h b = true)
    {t : List (Event α)} (run : Accepts (narrow g tests f) t) :
    Accepts (narrow g tests h) t := by
  apply accepts_widen _ run
  intro e mem
  simp only [narrow,List.mem_filter,List.all_eq_true,Bool.or_eq_true] at *
  exact ⟨mem.1,fun b hb => (mem.2 b hb).imp_right (imp b hb)⟩

def noEvent (permit : Nat → Bool) : Action → Bool
  | .visit l | .call l _ | .predicate l _ => permit l
  | _ => true

/-- A forward invariant. Every reachable monitored call is permitted,
even on paths that terminate in an error. -/
def confines (code : Graph) (permit : Nat → Bool) (mask : Nat) : Bool :=
  mask.testBit 1 && code.all fun e =>
    !mask.testBit e.src || (mask.testBit e.dst && noEvent permit e.act)

theorem confined {code : Graph} {permit : Nat → Bool} {mask : Nat}
    (ok : confines code permit mask = true) {t : List (Event α)} (h : Accepts code t) :
    ∀ e ∈ t, permit e.letter = true := by
  obtain ⟨s,rn⟩ := h
  simp only [confines,Bool.and_eq_true,List.all_eq_true] at ok
  obtain ⟨start,edges⟩ := ok
  suffices aux : ∀ {i : Nat} {u : Store} {xs : List (Event α)}, Path code i u xs →
      mask.testBit i = true → ∀ e ∈ xs, permit e.letter = true from aux rn start
  intro i u xs path
  induction path with
  | halt => simp
  | @step ed _ _ b x mem _ _ ih =>
    intro reached e he
    have good := edges ed mem
    simp only [reached,Bool.not_true,Bool.false_or,Bool.and_eq_true] at good
    rcases List.mem_append.mp he with he | he
    · have allow := good.2
      cases ha : ed.act <;> simp [ha,emit,noEvent] at he allow
      all_goals subst e; exact allow
    · exact ih good.1 e he

def registers (l : Nat) : Action → Bool
  | .visit i | .call i _ | .predicate i _ => i == l
  | _ => false

/-- Prove a specific operation must occur, using a backward invariant
for paths that have not yet passed through that operation. -/
def forces (g : Graph) (l : Nat) (m : Table) :=
  (m 0).need == .any && (m 1).need == .never &&
    g.all fun e => registers l e.act ||
      ((back true (m e.dst).need e.act).weaker (m e.src).need &&
        (back false (m e.dst).need e.act).weaker (m e.src).need)

theorem forced {g : Graph} {l : Nat} {m : Table} (check : forces g l m = true)
    {t : List (Event α)} (ok : Accepts g t) :
    ∃ e ∈ t, e.letter = l := by
  simp only [forces,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at check
  obtain ⟨⟨exit,start⟩,edges⟩ := check
  obtain ⟨s,path⟩ := ok
  suffices h : ∀ {i u} {xs : List (Event α)}, Path g i u xs →
      (m i).need.holds u ∨ ∃ e ∈ xs, e.letter = l by
    rcases h path with h|hit
    · rw [start] at h
      contradiction
    exact hit
  intro i u xs path
  induction path with
  | halt => exact .inl (by rw [exit]; trivial)
  | @step e _ _ b x mem en _ ih =>
    rcases Bool.or_eq_true_iff.mp (edges e mem) with here|test
    · right
      cases ae : e.act <;> simp [ae,registers] at here
      all_goals
        simp [emit,here]
    rcases ih with tag|⟨y,hy,eq⟩
    · have cond : (back b (m e.dst).need e.act).weaker (m e.src).need = true := by
        cases b
        · exact (Bool.and_eq_true_iff.mp test).2
        · exact (Bool.and_eq_true_iff.mp test).1
      exact .inl (Need.implies cond (backward en tag))
    · exact .inr ⟨y,List.mem_append.mpr (.inr hy),eq⟩

structure Body where
  name : String
  source : String
  code : Graph
  plan : Plan
  sites : Nat → Site
  guards : List Guard
  certified : ∀ {β : Type} {t : List (Event β)}, Accepts code t → Follows plan t

abbrev Library := Nat → Body

def Target.method (lib : Library) : Target → String
  | .body n => (lib n).name
  | .foreign name => name

def Body.active (b : Body) (model : Model α) (call : Call α) (localMap : Local α) :=
  narrow b.code b.guards fun g => g.admits (eval model call localMap g.expr).tag


/-- Failed internal calls can be arbitrary. A caller ignoring their
failure would still have an execution but would fail certification. -/
inductive Returns (lib : Library) (model : Model α) : Target → Call α → Prop
  | primitive {name c} (h : model.primitive name c) : Returns lib model (.foreign name) c
  | frame {id parent} (results : Local α) (t : List (Event (Call α)))
      (localCall : model.primitive (lib id).name parent)
      (path : Accepts ((lib id).active model parent results) t)
      (args : ∀ l c, ⟨l,true,c⟩ ∈ t → Bound model parent results ((lib id).sites l) l c)
      (children : ∀ l c, ⟨l,true,c⟩ ∈ t →
        Returns lib model ((lib id).sites l).target c) :
      Returns lib model (.body id) parent

variable {lib : Library} {model : Model α} {parent : Call α}

theorem Returns.primitive_call {target} (ok : Returns lib model target parent) :
    model.primitive (target.method lib) parent := by
  cases ok with
  | primitive h => exact h
  | frame _ _ h _ _ _ => exact h

structure Record (lib : Library) (model : Model α) (id : Nat) (parent : Call α)
    (results : Local α) (t : List (Event (Call α))) : Prop where
  control : Accepts ((lib id).active model parent results) t
  order : Follows (lib id).plan t
  args : ∀ l c, ⟨l,true,c⟩ ∈ t → Bound model parent results ((lib id).sites l) l c
  children : ∀ l c, ⟨l,true,c⟩ ∈ t → Returns lib model ((lib id).sites l).target c

variable {id : Nat} {results : Local α} {t : List (Event (Call α))}

theorem Returns.record (ok : Returns lib model (.body id) parent) :
    ∃ results t, Record lib model id parent results t := by
  cases ok with
  | frame mem ts _ path args children =>
    exact ⟨mem,ts,path,(lib id).certified (accepts_widen
      (fun _ h => (List.mem_filter.mp h).1) path),args,children⟩

theorem present {p : Plan} {ts : List (Event α)} (ok : Follows p ts)
    (step : Stage) (atStep : step ∈ p) :
    ∃ l ∈ step.must, ∃ x, (⟨l,true,x⟩ : Event α) ∈ ts := by
  induction ok with
  | nil => cases atStep
  | repeatCall _ _ _ ih =>
    obtain ⟨l,h,x,hx⟩ := ih atStep
    exact ⟨l,h,x,List.mem_cons_of_mem _ hx⟩
  | @advance _ _ l _ x here _ ih =>
    rcases List.mem_cons.mp atStep with e | mem
    · subst step
      exact ⟨l,here,x,List.mem_cons.mpr (.inl rfl)⟩
    obtain ⟨i,h,v,hv⟩ := ih mem
    exact ⟨i,h,v,List.mem_cons_of_mem _ hv⟩

def Invoked (lib : Library) (model : Model α) (id : Nat) (parent : Call α)
    (results : Local α) (l : Nat) :=
  ∃ c, Bound model parent results ((lib id).sites l) l c ∧
    Returns lib model ((lib id).sites l).target c

theorem Record.each (h : Record lib model id parent results t) (e) (he : e ∈ t) :
    e.passed = true ∧ Bound model parent results ((lib id).sites e.letter) e.letter e.data ∧
      Returns lib model ((lib id).sites e.letter).target e.data := by
  have good := h.order.passed e he
  rcases e with ⟨l,b,c⟩
  change b = true at good
  subst b
  exact ⟨rfl,h.args _ _ he,h.children _ _ he⟩

def Required (lib : Library) (model : Model α) (id : Nat) (parent : Call α)
    (results : Local α) :=
  ∀ s ∈ (lib id).plan, ∃ l ∈ s.must, Invoked lib model id parent results l

theorem Returns.required (ok : Returns lib model (.body id) parent) :
    ∃ results, Required lib model id parent results := by
  obtain ⟨r,_,h⟩ := ok.record
  refine ⟨r,?_⟩
  intro s mem
  obtain ⟨l,h1,c,hc⟩ := present h.order s mem
  exact ⟨l,h1,c,h.args l c hc,h.children l c hc⟩

theorem Required.atIndex (h : Required lib model id parent results)
    (i : Nat) (ls : List Nat)
    (w : ((lib id).plan[i]?.map Stage.must) = some ls) :
    ∃ l ∈ ls, Invoked lib model id parent results l := by
  cases hx : (lib id).plan[i]? with
  | none => rw [hx] at w; cases w
  | some s =>
    rw [hx] at w
    cases w
    exact h s (List.mem_of_getElem? hx)

theorem Required.one (h : Required lib model id parent results)
    (i l : Nat) (w : ((lib id).plan[i]?.map Stage.must) = some [l]) :
    Invoked lib model id parent results l := by
  obtain ⟨j,hj,pass⟩ := h.atIndex i [l] w
  exact List.mem_singleton.mp hj ▸ pass

theorem Required.either (h : Required lib model id parent results)
    (i l k : Nat) (w : ((lib id).plan[i]?.map Stage.must) = some [l,k]) :
    Invoked lib model id parent results l ∨ Invoked lib model id parent results k := by
  obtain ⟨j,hj,pass⟩ := h.atIndex i [l,k] w
  rcases List.mem_cons.mp hj with rfl | hr
  · exact .inl pass
  · exact .inr (List.mem_singleton.mp hr ▸ pass)

end FormalProof4FHE.HasteBoots.HayateRustCalls
