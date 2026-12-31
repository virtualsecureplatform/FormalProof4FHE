module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceOpenings

@[expose] public section
/-! Isolate the parts of each caller that run before the projected PCS. Only the methods in the certified plans may occur on a successful path. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustCalls HayateRustFlow HayateRustRun HayateRustChain
open HayateRustEntry HayateRustAccepted
open HayateRustDeferred (path)
open HayateRustRoles (singleGate handoffId keyId keySlot mainSlot)
open HayateRustVerifiers (role params setup packet gates opening comparisons head beforeOpening
  finish offset configId countId compareId checkId openId program Present from_path)

set_option maxHeartbeats 3600000
set_option maxRecDepth 30000

variable {α S : Type} {m : Model α} {fx : Effects α S} {a : Call α} {r : Local α}
    {t : List (Event (Call α))} {b : Bool} {k : Entry} {s : Surface} {x y z : S}

namespace Scope

def eligible (i : ℕ) : Bool :=
  decide (i < count) && ((8 ≤ i && i ≤ 16) || (21 ≤ i && i ≤ 30) || 37 ≤ i)

def inside : Target → Bool
  | .foreign name => name != verifyProjected
  | .body i => eligible i

def site (i l : ℕ) := inside ((library i).sites l).target

def allowed (i : ℕ) (plan : HayateRustFlow.Plan) :=
  plan.all fun step => step.loop.all (site i) && step.must.all (site i)

set_option maxHeartbeats 12000000 in
theorem checked : (List.range count).all
    (fun i => !eligible i || allowed i (library i).plan) = true := by decide +kernel

theorem closed (i : ℕ) (h : eligible i = true) : allowed i (library i).plan = true := by
  have lt : i < count := by
    have h' := h
    simp only [eligible,Bool.and_eq_true,decide_eq_true_eq] at h'
    exact h'.1
  have test := List.all_eq_true.mp checked i (List.mem_range.mpr lt)
  simpa only [h,Bool.not_true,Bool.false_or] using test

theorem front (k : Entry) : allowed k.outer prefixPlan = true := by cases k <;> decide +kernel

theorem first (b : Bool) (k : Entry) : allowed (role b k) (head b k) = true := by
  cases b <;> cases k <;> decide +kernel

theorem compare (b : Bool) (k : Entry) : site (role b k) (compareId b k) = true := by
  cases b <;> cases k <;> decide +kernel

theorem stages (b : Bool) (k : Entry) : allowed (role b k) (preparation b k) = true := by
  cases b <;> cases k <;> decide +kernel

variable {i l : ℕ} {ps : HayateRustFlow.Plan} {ls : List ℕ} {p : HayateRustFlow.Stage} {R : S → S → Prop}

theorem parts (h : allowed i (p :: ps) = true) :
    p.loop.all (site i) = true ∧ p.must.all (site i) = true ∧ allowed i ps = true := by
  simpa only [allowed,List.all_cons,Bool.and_eq_true,and_assoc] using h

theorem hits {es : List (Event α)} (order : Follows ps es) (ok : allowed i ps = true) :
    ∀ e ∈ es, site i e.letter = true := by
  induction order with
  | nil => simp
  | repeatCall _ mem _ ih =>
    exact List.forall_mem_cons.mpr ⟨List.all_eq_true.mp (parts ok).1 _ mem,ih ok⟩
  | advance _ mem _ ih =>
    exact List.forall_mem_cons.mpr ⟨List.all_eq_true.mp (parts ok).2.1 _ mem,ih (parts ok).2.2⟩

variable (refl : ∀ s, R s s) (trans : ∀ {s t u}, R s t → R t u → R s u)
    (base : ∀ {name c s t}, name ≠ verifyProjected → m.primitive name c → fx.leaf name c s t → R s t)
include refl trans base

theorem run {fn : Target} (h : Run library m fx fn a x y) (scope : inside fn = true) :
    R x y := by
  induction h with
  | foreign h call => exact base (bne_iff_ne.mp scope) h call
  | @frame id c _ _ r ts _ _ ctrl seq _ _ ih =>
    have order := (library id).certified (accepts_widen
      (fun _ h => (List.mem_filter.mp h).1) ctrl)
    exact seq.fold refl trans fun e he =>
      ih e he (order.passed e he) (hits order (closed id scope) e he)

theorem child (h : Child library m fx i a r t l x y) (here : site i l = true) : R x y := by
  obtain ⟨_,_,_,pass⟩ := h
  exact run refl trans base pass here

theorem chain (h : Chain (Child library m fx i a r t) ps x y)
    (scope : allowed i ps = true) : R x y := by
  induction h with
  | nil => exact refl _
  | cons loop mem call _ ih =>
    obtain ⟨repeatable,req,later⟩ := parts scope
    exact trans (loop.maintain (inv := R _) (refl _)
      (fun _ hm _ _ prior op =>
        trans prior (child refl trans base op (List.all_eq_true.mp repeatable _ hm))))
      (trans (child refl trans base call (List.all_eq_true.mp req _ mem)) (ih later))

end Scope

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
