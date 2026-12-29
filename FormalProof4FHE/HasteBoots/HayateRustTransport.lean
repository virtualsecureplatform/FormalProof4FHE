module
public import FormalProof4FHE.HasteBoots.HayateRustVersion

@[expose] public section
/-!
# Transport of the version at each actual dynamic dispatch
-/
namespace FormalProof4FHE.HasteBoots.HayateRustTransport

open HayateRustFlow HayateRustCalls HayateRustRun HayateRustAtFrame
open HayateRustSource HayateRustBootstrap
open HayateRustOrigin HayateRustEntry
open HayateRustVersion
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {α S : Type} {es : List (Line α S)} {model : Model α} {a : Call α}
    {i : Nat} {x y : S} {invoke : HayateRustOperands.Invoke α S}
variable {d k : Nat} {ps : Plan} {fn : Body} {r : Local α} {c : Call α}
theorem positions {xs : List (Event α)} (h : Follows ps xs)
    (ok : ps.all (fun g => (g.loop ++ g.must).all (checkedSite fn d)) = true) :
    ∀ e ∈ xs, checkedSite fn d e.letter = true := by
  induction h with
  | nil => simp
  | repeatCall data mem _ ih =>
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).1 _
        (List.mem_append_left _ mem)
    exact ih ok e he
  | advance data mem _ ih =>
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).1 _
        (List.mem_append_right _ mem)
    exact ih (Bool.and_eq_true_iff.mp ok).2 e he

theorem position {xs : List (Event α)} (h : Follows ps xs)
    (ok : ps.any (fun s => s.must == [8]) = true) : ∃ e ∈ xs, e.letter = 8 := by
  induction h with
  | nil => cases ok
  | repeatCall data mem _ ih =>
    obtain ⟨e,he,eq⟩ := ih ok
    exact ⟨e,List.mem_cons_of_mem _ he,eq⟩
  | @advance stage _ _ _ data mem _ ih =>
    rcases Bool.or_eq_true_iff.mp ok with e | e
    · have eq : stage.must = [8] := beq_iff_eq.mp e
      rw [eq] at mem
      exact ⟨_,List.mem_cons_self,List.mem_singleton.mp mem⟩
    obtain ⟨e,he,eq⟩ := ih e
    exact ⟨e,List.mem_cons_of_mem _ he,eq⟩

def Access (fn : Body) (es : List (Line α S)) :=
  ∀ e ∈ es, (fn.sites e.letter).target = .foreign getter →
    Version 2 (e.data.call.arg 0) → Version 1 e.data.call.out

def Boundaries (fn : Body) (model : Model α) (a : Call α) (r : Local α)
    (es : List (Line α S)) :=
  ∀ e ∈ es, Bound model a r (fn.sites e.letter) e.letter e.data.call

theorem result (ok : getterCode fn = true)
    (run : Follows fn.plan es) (sites : Boundaries fn model a r es)
    (access : Access fn es) (v : Version 2 (a.arg 0)) :
    Version 1 (r 8) := by
  obtain ⟨s,h⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨e,he,eq⟩ := position run h
  have values := sites e he
  have used := access e he
  rw [eq] at values used
  split at s
  next name _ x =>
    rw [x] at values used
    have ret : r 8 = e.data.call.out := values.1
    have arg : e.data.call.arg 0 = a.arg 0 := values.2.2.1
    rw [ret]
    exact used (congrArg Target.foreign (beq_iff_eq.mp s)) (arg.symm ▸ v)
  cases s
theorem supply {args : List (List Expr)}
    (m : transfer fn d k args = true)
    (known : alternatives model a r c args)
    (called : Follows fn.plan es) (sites : Boundaries fn model a r es)
    (access : Access fn es) (v : Version d (a.arg 0)) : Version k (c.arg 0) := by
  unfold transfer at m
  split at m
  · obtain rfl := beq_iff_eq.mp m
    have arg : c.arg 0 = a.arg 0 := known.1
    rwa [arg]
  · obtain rfl := beq_iff_eq.mp m
    have arg : c.arg 0 = (a.arg 0).get 0 := known.1
    rw [arg]
    exact fun _ => v (Nat.succ_ne_zero _)
  · obtain ⟨pairs,slot⟩ := Bool.and_eq_true_iff.mp m
    obtain ⟨d2,k1⟩ := Bool.and_eq_true_iff.mp pairs
    have arg : c.arg 0 = r 8 := known.1
    rw [arg,beq_iff_eq.mp k1]
    rw [beq_iff_eq.mp d2] at v
    exact result slot called sites access v
  cases m

theorem delivered (h : Facts model invoke i a x y es)
    (access : Access (library i) es) (start : Ready i a)
    {e : Line α S} (he : e ∈ es) {j : Nat}
    (hit : ((library i).sites e.letter).target = .body j) :
    Ready j e.data.call := by
  obtain ⟨r,_,args⟩ := h.active
  have checked := positions h.order (fn := library i) (d := depth i) (covered i) e he
  simp only [checkedSite,hit] at checked
  rcases Bool.or_eq_true_iff.mp checked with none | matchArgs
  · exact fun ne => False.elim (ne (beq_iff_eq.mp none))
  exact supply matchArgs (args e he).2.2 h.order args access start
end
end FormalProof4FHE.HasteBoots.HayateRustTransport
