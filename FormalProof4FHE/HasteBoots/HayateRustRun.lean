module
public import FormalProof4FHE.HasteBoots.HayateRustCalls

@[expose] public section
/-!
# State threading on the extracted Rust call graph

A completed invocation visits its callees in the order of the actual
control path. A child receives the state left by its predecessor.
Only leaves perform external operations. A method interpretation may
also constrain its arguments, returned value and entry and exit states.

Erasing state gives a return derivation on the same graph. Conversely
any relation preserved by each leaf and by sequential composition is
preserved on the whole tree.
-/
namespace FormalProof4FHE.HasteBoots.HayateRustRun

open HayateRustCalls HayateRustFlow

variable {α S : Type}

structure Span (α S : Type) where
  call : Call α
  start : S
  stop : S

abbrev Line (α S : Type) := Event (Span α S)

def forget (e : Line α S) : Event (Call α) := ⟨e.letter,e.passed,e.data.call⟩

inductive Across : S → List (Line α S) → S → Prop
  | nil (s) : Across s [] s
  | cons {s t u es} (l : Nat) (b : Bool) (c : Call α) (tail : Across t es u) :
      Across s (⟨l,b,⟨c,s,t⟩⟩::es) u

variable {p : Nat} {s : Store} {t : List (Line α S)} {g : Graph}

theorem erase (h : Path g p s t) : Path g p s (t.map forget) := by
  induction h with
  | halt => exact .halt _
  | @step e _ ts b x mem ok _ ih =>
    have ev : (emit b x e.act).map forget = emit b x.call e.act := by
      cases e.act <;> rfl
    rw [List.map_append,ev]
    exact .step b _ mem ok ih

structure Effects (α S : Type) where
  region : Body → Call α → S → S → List (Line α S) → Prop
  leaf : String → Call α → S → S → Prop

inductive Run (lib : Library) (m : Model α) (fx : Effects α S) : Target → Call α → S → S → Prop
  | foreign {name c s t}
      (result : m.primitive name c) (call : fx.leaf name c s t) :
      Run lib m fx (.foreign name) c s t
  | frame {id c s u} (results : Local α) (ts : List (Line α S))
      (result : m.primitive (lib id).name c)
      (states : fx.region (lib id) c s u ts)
      (path : Accepts ((lib id).active m c results) ts)
      (sequence : Across s ts u)
      (args : ∀ e ∈ ts, e.passed = true →
        Bound m c results ((lib id).sites e.letter) e.letter e.data.call)
      (sub : ∀ e ∈ ts, e.passed = true →
        Run lib m fx ((lib id).sites e.letter).target e.data.call e.data.start e.data.stop) :
      Run lib m fx (.body id) c s u

variable {lib : Library} {m : Model α} {fx : Effects α S}
    {fn : Target} {c : Call α} {x y : S}

theorem Run.returns (exec : Run lib m fx fn c x y) : Returns lib m fn c := by
  induction exec with
  | foreign result _ => exact .primitive result
  | @frame id c _ _ r ts result _ path _ args _ ih =>
    obtain ⟨s,h⟩ := path
    refine .frame r (ts.map forget) result ⟨s,erase h⟩ ?_ ?_
    · intro l a ha
      obtain ⟨⟨k,b,w⟩,hw,eq⟩ := List.mem_map.mp ha
      cases eq
      exact args _ hw rfl
    · intro l a ha
      obtain ⟨⟨k,b,w⟩,hw,eq⟩ := List.mem_map.mp ha
      cases eq
      exact ih _ hw rfl

theorem Across.fold {R : S → S → Prop} (refl : ∀ s, R s s)
    (trans : ∀ {s t u}, R s t → R t u → R s u)
    (path : Across x t y) (all : ∀ e ∈ t, R e.data.start e.data.stop) : R x y := by
  induction path with
  | nil => exact refl _
  | cons _ _ _ _ ih =>
    exact trans (all _ List.mem_cons_self) (ih fun e h => all e (List.mem_cons_of_mem _ h))

theorem Run.fold {R : S → S → Prop} (refl : ∀ s, R s s)
    (trans : ∀ {s t u}, R s t → R t u → R s u)
    (primitive : ∀ {name c s t}, m.primitive name c → fx.leaf name c s t → R s t)
    (exec : Run lib m fx fn c x y) : R x y := by
  induction exec with
  | foreign h call => exact primitive h call
  | @frame id c _ _ r ts _ _ ctrl seq _ _ ih =>
    have order := (lib id).certified (accepts_widen
      (fun _ h => (List.mem_filter.mp h).1) ctrl)
    exact seq.fold refl trans fun e he => ih e he (order.passed e he)


/-- A subgraph that is closed under all of its call sites. This includes
looping and conditional calls even when their results are discarded. -/
def Closed (lib : Library) (inside : String → Bool) :=
  ∀ i, inside (lib i).name = true → ∀ l, inside (((lib i).sites l).target.method lib) = true

theorem Run.closed {inside : String → Bool} (closed : Closed lib inside)
    {R : S → S → Prop} (refl : ∀ s, R s s)
    (trans : ∀ {s t u}, R s t → R t u → R s u)
    (primitive : ∀ {name c s t}, inside name = true →
      m.primitive name c → fx.leaf name c s t → R s t)
    (exec : Run lib m fx fn c x y) (scope : inside (fn.method lib) = true) : R x y := by
  induction exec with
  | foreign h call => exact primitive scope h call
  | @frame id c _ _ r ts _ _ ctrl seq _ _ ih =>
    have order := (lib id).certified (accepts_widen
      (fun _ h => (List.mem_filter.mp h).1) ctrl)
    exact seq.fold refl trans fun e he => ih e he (order.passed e he) (closed id scope _)

/-- A closed family defined on function identifiers. This permits different
monomorphizations, including several of the same Rust function. -/
theorem Run.restricted {allow : Target → Bool}
    (closed : ∀ i, allow (.body i) = true → ∀ l, allow ((lib i).sites l).target = true)
    {R : S → S → Prop} (refl : ∀ s, R s s)
    (trans : ∀ {s t u}, R s t → R t u → R s u)
    (primitive : ∀ {name c s t}, allow (.foreign name) = true →
      m.primitive name c → fx.leaf name c s t → R s t)
    (exec : Run lib m fx fn c x y) (scope : allow fn = true) : R x y := by
  induction exec with
  | foreign h call => exact primitive scope h call
  | @frame id c _ _ r ts _ _ ctrl seq _ _ ih =>
    have order := (lib id).certified (accepts_widen
      (fun _ h => (List.mem_filter.mp h).1) ctrl)
    exact seq.fold refl trans fun e he => ih e he (order.passed e he) (closed id scope _)
/-- Relate a child invocation to the complete operation history. -/
theorem Across.split {R : S → S → Prop} (refl : ∀ s, R s s)
    (trans : ∀ {s t u}, R s t → R t u → R s u)
    (path : Across x t y) (all : ∀ e ∈ t, R e.data.start e.data.stop)
    (e : Line α S) (mem : e ∈ t) : R x e.data.start ∧ R e.data.stop y := by
  induction path with
  | nil => cases mem
  | cons _ _ _ tail ih =>
    have h := fun f hf => all f (List.mem_cons_of_mem _ hf)
    rcases List.mem_cons.mp mem with rfl | ht
    · exact ⟨refl _,tail.fold refl trans h⟩
    obtain ⟨left,right⟩ := ih h ht
    exact ⟨trans (all _ List.mem_cons_self) left,right⟩

variable {m' : Model α}

theorem eval_eq (names : m.named = m'.named) (a : Call α) (r : Local α) :
    eval m a r = eval m' a r := by
  funext x
  induction x <;> simp_all only [eval]

theorem inputs_eq (names : m.named = m'.named) (a : Call α) (r : Local α)
    (d : Call α) (i : Nat) (xs : List Expr) :
    inputs m a r d i xs = inputs m' a r d i xs := by
  induction xs generalizing i with
  | nil => rfl
  | cons e es ih => cases e <;> simp only [inputs,eval_eq names,ih]

theorem alternatives_eq (names : m.named = m'.named) (a : Call α) (r : Local α)
    (d : Call α) (xs : List (List Expr)) :
    alternatives m a r d xs = alternatives m' a r d xs := by
  induction xs with
  | nil => rfl
  | cons e es ih =>
    cases es with
    | nil => simp only [alternatives,inputs_eq names]
    | cons y ys =>
      change (inputs m a r d 0 e ∨ alternatives m a r d (y :: ys)) =
        (inputs m' a r d 0 e ∨ alternatives m' a r d (y :: ys))
      rw [inputs_eq names,ih]

theorem active_eq (names : m.named = m'.named) (b : Body) (a : Call α) (r : Local α) :
    b.active m a r = b.active m' a r := by
  rw [Body.active,Body.active,eval_eq names]

theorem bound_eq (names : m.named = m'.named) (a : Call α) (r : Local α)
    (site : Site) (l : Nat) (d : Call α) :
    Bound m a r site l d = Bound m' a r site l d := by
  rw [Bound,Bound,alternatives_eq names]

theorem weaken (names : m.named = m'.named)
    (impl : ∀ n a, m.primitive n a → m'.primitive n a)
    (h : Returns lib m fn c) : Returns lib m' fn c := by
  induction h with
  | primitive ok => exact .primitive (impl _ _ ok)
  | frame r ts ok ran args _ ih =>
    refine .frame r ts (impl _ _ ok) ?_ ?_ ih
    · rwa [← active_eq names]
    intro l a ha
    rw [← bound_eq names]
    exact args _ _ ha

/-- Strengthening rule. In the frame case the new interpretation may
use all actual child returns. Every child is reached from the same
start and can be followed to the same final state. -/
theorem Run.refineModel {R : S → S → Prop} {init last : S}
    (names : m.named = m'.named)
    (refl : ∀ s, R s s) (trans : ∀ {s t u}, R s t → R t u → R s u)
    (primitive : ∀ {name a s t}, m.primitive name a → fx.leaf name a s t → R s t)
    (onLeaf : ∀ {name a s t}, Run lib m fx (.foreign name) a s t →
      m.primitive name a → fx.leaf name a s t → R init s → R t last → m'.primitive name a)
    (onBody : ∀ {id a s t es}, Run lib m fx (.body id) a s t →
      m.primitive (lib id).name a → fx.region (lib id) a s t es →
      R init s → R s t → R t last →
      (∀ e ∈ es, Returns lib m' ((lib id).sites e.letter).target e.data.call) →
      m'.primitive (lib id).name a)
    (exec : Run lib m fx fn c x y) (pre : R init x) (post : R y last) :
    Returns lib m' fn c := by
  induction exec with
  | foreign h call => exact .primitive (onLeaf (.foreign h call) h call pre post)
  | @frame id a s u r ts ok region ctrl seq args sub ih =>
    have order := (lib id).certified (accepts_widen
      (fun _ h => (List.mem_filter.mp h).1) ctrl)
    have parts : ∀ e ∈ ts, R e.data.start e.data.stop := fun e h =>
      (sub e h (order.passed e h)).fold refl trans primitive
    have children : ∀ e ∈ ts, Returns lib m' ((lib id).sites e.letter).target e.data.call := by
      intro e he
      obtain ⟨left,right⟩ := seq.split refl trans parts e he
      exact ih e he (order.passed e he) (trans pre left) (trans right post)
    refine .frame r (ts.map forget)
      (onBody (.frame r ts ok region ctrl seq args sub) ok region pre (seq.fold refl trans parts) post children) ?_ ?_ ?_
    · rw [← active_eq names]
      obtain ⟨k,h⟩ := ctrl
      exact ⟨k,erase h⟩
    · intro l d hd
      obtain ⟨⟨k,b,w⟩,hw,eq⟩ := List.mem_map.mp hd
      cases eq
      rw [← bound_eq names]
      exact args _ hw rfl
    · intro l d hd
      obtain ⟨⟨k,b,w⟩,hw,eq⟩ := List.mem_map.mp hd
      cases eq
      exact children _ hw

end FormalProof4FHE.HasteBoots.HayateRustRun
