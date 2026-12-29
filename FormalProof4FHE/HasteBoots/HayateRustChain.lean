module
public import FormalProof4FHE.HasteBoots.HayateRustRun

@[expose] public section
/-!
# Ordered decomposition of a successful frame

Each transition carries a child execution and the operand equalities
from a single path through the parent. A repeated stage can be discharged
with a loop invariant. A stage without a loop yields adjacent states.
-/
namespace FormalProof4FHE.HasteBoots.HayateRustChain

open HayateRustCalls HayateRustRun HayateRustFlow

variable {α S : Type} {x y z : S} {i l : Nat} {ls : List Nat}
    {ps : Plan} {R : Nat → S → S → Prop}

inductive Many (R : Nat → S → S → Prop) (allowed : List Nat) : S → S → Prop
  | nil {x : S} : Many R allowed x x
  | cons {x y z : S} {l : Nat} (mem : l ∈ allowed) (call : R l x y) (tail : Many R allowed y z) :
      Many R allowed x z

theorem Many.maintain {inv : S → Prop}
    (loop : Many R ls x y) (init : inv x)
    (step : ∀ i ∈ ls, ∀ t u, inv t → R i t u → inv u) : inv y := by
  induction loop with
  | nil => exact init
  | cons h call _ ih => exact ih (step _ h _ _ init call)

theorem Many.absent (loop : Many R ls x y)
    (no : ∀ i ∈ ls, ∀ t u, ¬ R i t u) : x = y := by
  cases loop with
  | nil => rfl
  | cons h call _ => exact False.elim (no _ h _ _ call)

inductive Chain (R : Nat → S → S → Prop) : Plan → S → S → Prop
  | nil {x : S} : Chain R [] x x
  | cons {x y z u : S} {l : Nat} {p : Stage} {ps : Plan} (loop : Many R (Stage.loop p) x y)
      (mem : l ∈ p.must) (call : R l y z) (tail : Chain R ps z u) :
      Chain R (p::ps) x u

theorem Chain.done (h : Chain R [] x y) : x = y := by cases h; rfl

theorem Chain.next (h : Chain R (⟨[],[i]⟩::ps) x y) :
    ∃ t, R i x t ∧ Chain R ps t y := by
  cases h with
  | cons loop mem call tail =>
    have eq := loop.absent (by simp)
    rw [eq]
    exact ⟨_,List.mem_singleton.mp mem ▸ call,tail⟩

theorem Chain.until (h : Chain R (⟨ls,[i]⟩::ps) x y) :
    ∃ t u, Many R ls x t ∧ R i t u ∧ Chain R ps u y := by
  cases h with
  | cons loop mem call tail => exact ⟨_,_,loop,List.mem_singleton.mp mem ▸ call,tail⟩

theorem Chain.only (h : Chain R (⟨ls,[i,l]⟩::ps) x y)
    (no : ∀ j ∈ l::ls, ∀ t u, ¬ R j t u) :
    ∃ t, R i x t ∧ Chain R ps t y := by
  cases h with
  | cons loop mem call tail =>
    have eq := loop.absent (fun j hj => no j (List.mem_cons_of_mem _ hj))
    rw [eq]
    rcases List.mem_cons.mp mem with rfl|h
    · exact ⟨_,call,tail⟩
    exact False.elim (no _ List.mem_cons_self _ _ (List.mem_singleton.mp h ▸ call))

theorem Chain.split {qs : Plan} (h : Chain R (ps ++ qs) x y) :
    ∃ t, Chain R ps x t ∧ Chain R qs t y := by
  induction ps generalizing x with
  | nil => exact ⟨_,.nil,h⟩
  | cons p ps ih =>
    cases h with
    | cons loop mem head tail =>
      obtain ⟨_,left,right⟩ := ih tail
      exact ⟨_,.cons loop mem head left,right⟩

theorem Chain.fold {V : S → S → Prop}
    (refl : ∀ t, V t t) (trans : ∀ {u v w}, V u v → V v w → V u w)
    (step : ∀ {l t u}, R l t u → V t u)
    (h : Chain R ps x y) : V x y := by
  induction h with
  | nil => exact refl _
  | cons loop _ call _ ih =>
    exact trans (loop.maintain (inv := V _) (refl _) (fun _ _ _ _ a b => trans a (step b)))
      (trans (step call) ih)

theorem Chain.before (h : Chain R (ls.map (fun j => (⟨[],[j]⟩ : Stage)) ++ ps) x y) :
    ∃ t, Chain R (ls.map (fun j => (⟨[],[j]⟩ : Stage))) x t ∧ Chain R ps t y := by
  induction ls generalizing x with
  | nil => exact ⟨_,.nil,h⟩
  | cons j js ih =>
    obtain ⟨_,head,rest⟩ := h.next
    obtain ⟨_,left,right⟩ := ih rest
    exact ⟨_,.cons .nil List.mem_cons_self head left,right⟩

variable {es : List (Line α S)}

theorem thread (path : Across x es y) (order : Follows ps (es.map forget))
    (all : ∀ e ∈ es, R e.letter e.data.start e.data.stop) : Chain R ps x y := by
  induction path generalizing ps with
  | nil => cases order; exact .nil
  | cons l b c _ ih =>
    have call := all _ List.mem_cons_self
    have later := fun p (hp : Follows p _) => ih hp (fun e h => all e (List.mem_cons_of_mem _ h))
    simp only [List.map_cons,forget] at order
    cases order with
    | repeatCall _ here tail =>
      cases later _ tail with
      | cons loop mem head rest => exact .cons (.cons here call loop) mem head rest
    | advance _ here tail => exact .cons .nil here call (later _ tail)


variable {lib : Library} {m : Model α} {fx : Effects α S}
    {a : Call α} {r : Local α} {ts : List (Event (Call α))}

/-- A step refers to the same child call as its occurrence in the frame. -/
def Child (lib : Library) (m : Model α) (fx : Effects α S) (i : Nat)
    (a : Call α) (r : Local α) (ts : List (Event (Call α))) (l : Nat) (x y : S) :=
  ∃ c, (⟨l,true,c⟩ : Event (Call α)) ∈ ts ∧
    Bound m a r ((lib i).sites l) l c ∧ Run lib m fx ((lib i).sites l).target c x y

theorem decompose (h : Run lib m fx (.body i) a x y) :
    ∃ r ts, Record lib m i a r ts ∧
      ∀ ps, Follows ps ts → Chain (Child lib m fx i a r ts) ps x y := by
  cases h with
  | @frame i a x y r es _ _ path seq args sub =>
    obtain ⟨s,run⟩ := path
    have active : Accepts ((lib i).active m a r) (es.map forget) := ⟨s,erase run⟩
    have order := (lib i).certified (accepts_widen (fun _ h => (List.mem_filter.mp h).1) active)
    refine ⟨r,es.map forget,⟨active,order,?_,?_⟩,?_⟩
    · intro l c hc
      obtain ⟨⟨j,b,t⟩,ht,eq⟩ := List.mem_map.mp hc
      cases eq
      exact args _ ht rfl
    · intro l c hc
      obtain ⟨⟨j,b,t⟩,ht,eq⟩ := List.mem_map.mp hc
      cases eq
      exact (sub _ ht rfl).returns
    · intro ps ch
      apply thread seq ch
      intro e he
      have member := List.mem_map_of_mem (f := forget) he
      have pass : e.passed = true := order.passed _ member
      refine ⟨_,?_,args _ he pass,sub _ he pass⟩
      rw [← pass]
      exact member

theorem no_child (only : ∀ e ∈ ts, e.letter ≠ l) :
    ¬ Child lib m fx i a r ts l x y := by
  rintro ⟨c,mem,_⟩
  exact only _ mem rfl

end FormalProof4FHE.HasteBoots.HayateRustChain
