module
public import FormalProof4FHE.HasteBoots.HayateRustOpening

@[expose] public section
/-!
# WHIR round checks on submitted data

Follow both concrete round closures. The zero BEEP setting rules
out the alternative verifier and forces an empty vector of halves.
In particular the nonempty quadratic checks are on the messages
of the indexed round, with its own public folding factor.
-/
namespace FormalProof4FHE.HasteBoots.HayateRustRounds

open HayateRustFlow HayateRustCalls HayateRustSource HayateRustEntry HayateRustOpening

set_option maxRecDepth 24000
set_option maxHeartbeats 3500000

variable {α : Type} {m : Model α} {a : Call α} {lifted : Bool}

def enabled (empty : Bool) (g : Guard) : Bool :=
  match g.expr with
  | .arg 6 => g.admits 0
  | .length (.arg 2) => if g.tags = [0] then g.positive == empty else true
  | _ => true

theorem admitted (r : Local α) (off : a.arg 6 = .word 0) (g : Guard)
    (allowed : g.admits (eval m a r g.expr).tag = true) :
    enabled ((a.arg 2).len == 0) g = true := by
  unfold enabled
  split
  next h => simpa only [h,eval,off,Value.tag] using allowed
  next h =>
    split
    next e =>
      simp only [h,eval,Value.tag,Guard.admits,e,List.contains_cons,List.contains_nil,
        Bool.or_false,beq_iff_eq] at allowed
      exact beq_iff_eq.mpr allowed.symm
    · rfl
  · rfl

def permits (empty : Bool) (l : Nat) : Bool :=
  (l != 1 && l != 2) || (empty && l == 1)

private theorem certified (empty : Bool) :
    confines (narrow beep.code beep.guards (enabled empty))
      (permits empty) (beep.reachable empty) = true := by
  cases empty <;> decide +kernel

def Invokes (model : Model α) (ps k i : Value α) :=
  ∃ c, model.primitive rounds c ∧ c.arg 1 = ps ∧ c.arg 3 = k ∧ c.arg 4 = i

theorem disabled (off : a.arg 6 = .word 0) (ok : Accepted m beep.id a) :
    (a.arg 2).len = 0 ∧ Invokes m (a.arg 1) (a.arg 4) (a.arg 5) := by
  obtain ⟨r,t,h⟩ := ok.record
  let empty := (a.arg 2).len == 0
  have subset : Accepts (narrow beep.code beep.guards (enabled empty)) t :=
    accepts_narrow (f := fun b => b.admits (eval m a r b.expr).tag)
      (fun b _ p => admitted r off b p) h.control
  obtain ⟨l,mem,c,hc⟩ := present h.order ⟨[4,5,6],[1,2]⟩ (List.mem_of_getElem? (i := 0) rfl)
  have pass : permits empty l = true :=
    confined (certified empty) subset ⟨l,true,c⟩ hc
  have good : (a.arg 2).len = 0 ∧ l = 1 := by
    simp at mem
    rcases mem with rfl|rfl
    · exact ⟨by simpa [permits,empty] using pass,rfl⟩
    · simp [permits] at pass
  obtain ⟨zero,rfl⟩ := good
  obtain ⟨_,_,vs⟩ := h.args _ _ hc
  exact ⟨zero,c,(h.children _ _ hc).primitive_call,vs.1,vs.2.2.1,vs.2.2.2.1⟩

def stepId (b : Bool) := if b then liftStep.id else plainStep.id

def verifiedPow := "pcs::whir::verify_pow"

def Round (model : Model α) (p k i : Value α) :=
  (p.get 3).len = 0 ∧ Invokes model (p.get 5) k i ∧
    ∃ c, model.primitive verifiedPow c ∧ c.arg 2 = p.get 6

theorem step (off : (a.arg 1).get 3 = .word 0) (ok : Accepted m (stepId lifted) a) :
    Round m ((a.arg 1).get 1) ((a.arg 1).get 2) ((a.arg 1).get 0) := by
  obtain ⟨_,h⟩ := ok.required
  cases lifted <;> (
    obtain ⟨c,⟨_,_,cs⟩,hc⟩ := h.one 1 3 rfl
    first
    | obtain ⟨v,⟨_,_,vs⟩,hv⟩ := h.one 5 8 rfl
    | obtain ⟨v,⟨_,_,vs⟩,hv⟩ := h.one 5 9 rfl
    have facts := disabled (m := m) (a := v) (Eq.trans vs.2.2.2.2.2.1 off) hv
    have ps : v.arg 1 = ((a.arg 1).get 1).get 5 := vs.1
    have halves : v.arg 2 = ((a.arg 1).get 1).get 3 := vs.2.1
    have k : v.arg 4 = (a.arg 1).get 2 := vs.2.2.2.1
    have i : v.arg 5 = (a.arg 1).get 0 := vs.2.2.2.2.1
    rw [ps,halves,k,i] at facts
    exact ⟨facts.1,facts.2,c,hc.primitive_call,cs.2.1⟩)

def visit (b : Bool) :=
  if b then "pcs::whir::visit_whir_rounds<liftStep>"
  else "pcs::whir::visit_whir_rounds<plainStep>"

def base (b : Bool) (p : Value α) := if b then p.get 3 else p

def publicParams (b : Bool) (p : Value α) := base b ((p.get 7).get 0)
def roundList (b : Bool) := if b then 9 else 7

def Runs (model : Model α) (b : Bool) (params p : Value α) :=
  Invokes model (p.get (roundField b)) ((params.get 2).get 0) (.word 0) ∧
  ∃ c, model.primitive (visit b) c ∧ c.arg 0 = p.get (roundList b) ∧
    c.arg 1 = params.get 2 ∧ c.arg 2 = params.get 8

theorem inner (ok : Accepted m (whir lifted) a) :
    Runs m lifted (base lifted (a.arg 0)) (a.arg 4) := by
  obtain ⟨_,h⟩ := ok.required
  cases lifted <;> (
    obtain ⟨c,⟨_,_,xs⟩,hc⟩ := h.one 1 2 rfl
    obtain ⟨d,⟨_,_,ys⟩,hd⟩ := h.one 2 3 rfl
    exact ⟨⟨c,hc.primitive_call,xs.1,xs.2.2.1,xs.2.2.2.1⟩,
      d,hd.primitive_call,ys.1,ys.2.1,ys.2.2.1⟩)

theorem from_opening {params stages proof : Value α}
    (ok : Checked m lifted params stages proof) :
    Runs m lifted (publicParams lifted params) (whirProof lifted proof) := by
  obtain ⟨_,_,_,_,_,_,w,_,_,_,_,_,bind,_,_,_,hw,wp,_,_,eq,_⟩ := ok
  have h := inner (lifted := lifted) hw
  rw [wp,bind,eq] at h
  exact h

abbrev queryMethod := "pcs::whir::sample_indices"
abbrev extensionMethod := "pcs::whir::verify_ext_opening"
abbrev coinMethod := "pcs::whir::sample_ext_challenge"

theorem guard_not_one (g : Guard) {v : Nat} (ne : v ≠ 1)
    (ok : g.admits v = true) : (!(g.positive && g.tags == [1])) = true := by
  by_cases e : g.tags = [1]
  · simp [Guard.admits,e,ne] at ok
    simp [ok]
  simp [e]

theorem per_step (r : Local α) (ne : ((a.arg 1).get 0).tag ≠ 1) (g : Guard)
    (ok : g.admits (eval m a r g.expr).tag = true) : plainStep.later g = true := by
  unfold plainStep.later
  split
  next h => rw [h] at ok; exact guard_not_one g ne ok
  · rfl

theorem final_plain (r : Local α) (ne : ((a.arg 0).get 2).len ≠ 1) (g : Guard)
    (ok : g.admits (eval m a r g.expr).tag = true) : plainChecks.later g = true := by
  unfold plainChecks.later
  split
  next h => rw [h] at ok; exact guard_not_one g ne ok
  · rfl

theorem final_lift (r : Local α) (ne : (((a.arg 0).get 3).get 2).len ≠ 1) (g : Guard)
    (ok : g.admits (eval m a r g.expr).tag = true) : liftChecks.later g = true := by
  unfold liftChecks.later
  split
  next h => rw [h] at ok; exact guard_not_one g ne ok
  · rfl

variable {t : List (Event (Call α))} {r : Local α}

private theorem per_path
    (h : Record library m (stepId lifted) a r t)
    (ne : ((a.arg 1).get 0).tag ≠ 1) : ∃ e ∈ t, e.letter = 7 := by
  cases lifted
  · exact plainStep.extension (accepts_narrow
      (f := fun g => g.admits (eval m a r g.expr).tag)
      (fun g _ x => per_step r ne g x) h.control)
  · exact liftStep.extension (accepts_narrow
      (f := fun g => g.admits (eval m a r g.expr).tag)
      (fun g _ x => per_step r ne g x) h.control)

private theorem final_path
    (h : Record library m (whir lifted) a r t)
    (ne : ((base lifted (a.arg 0)).get 2).len ≠ 1) : ∃ e ∈ t, e.letter = 7 := by
  cases lifted
  · exact plainChecks.extension (accepts_narrow
      (f := fun g => g.admits (eval m a r g.expr).tag)
      (fun g _ x => final_plain r ne g x) h.control)
  · exact liftChecks.extension (accepts_narrow
      (f := fun g => g.admits (eval m a r g.expr).tag)
      (fun g _ x => final_lift r ne g x) h.control)

def Sampled (model : Model α) (id : Nat) (a : Call α) (site : Nat) (later : Prop) :=
  ∃ r t q, Record library model id a r t ∧
    (⟨site,true,q⟩ : Event (Call α)) ∈ t ∧ model.primitive queryMethod q ∧
    (later → ∃ c, (⟨7,true,c⟩ : Event (Call α)) ∈ t ∧ model.primitive extensionMethod c)

private theorem produce {id stage site : Nat} {later : Prop}
    (h : Record library m id a r t)
    (pos : ((library id).plan[stage]?).map Stage.must = some [site])
    (sampler : Target.method library ((library id).sites site).target = queryMethod)
    (tree : Target.method library ((library id).sites 7).target = extensionMethod)
    (pass : later → ∃ e ∈ t, e.letter = 7) :
    Sampled m id a site later := by
  cases atStage : (library id).plan[stage]? with
  | none => rw [atStage] at pos; cases pos
  | some st =>
    rw [atStage] at pos
    have one : st.must = [site] := Option.some.inj pos
    obtain ⟨l,hl,q,hq⟩ := present h.order st (List.mem_of_getElem? atStage)
    rw [one] at hl
    obtain rfl := List.mem_singleton.mp hl
    have hq' := (h.children _ _ hq).primitive_call
    rw [sampler] at hq'
    refine ⟨r,t,q,h,hq,hq',?_⟩
    intro next
    obtain ⟨⟨k,b,c⟩,he,hs⟩ := pass next
    change k = 7 at hs
    subst k
    have good : b = true := h.order.passed _ he
    subst b
    have hc := (h.children _ _ he).primitive_call
    rw [tree] at hc
    exact ⟨c,he,hc⟩

theorem queries (ok : Accepted m (stepId lifted) a) :
    Sampled m (stepId lifted) a 4 (((a.arg 1).get 0).tag ≠ 1) := by
  obtain ⟨_,_,h⟩ := ok.record
  refine produce (stage := 2) h ?_ ?_ ?_ (per_path h) <;> cases lifted <;> rfl

theorem last_queries (ne : ((base lifted (a.arg 0)).get 2).len ≠ 1)
    (ok : Accepted m (whir lifted) a) :
    Sampled m (whir lifted) a 5 True := by
  obtain ⟨_,_,h⟩ := ok.record
  refine produce (stage := 4) h ?_ ?_ ?_ (fun _ => final_path h ne) <;> cases lifted <;> rfl

theorem final_opening {params stages proof : Value α}
    (ne : ((publicParams lifted params).get 2).len ≠ 1)
    (ok : Checked m lifted params stages proof) :
    ∃ a : Call α, a.arg 0 = (params.get 7).get 0 ∧ a.arg 4 = whirProof lifted proof ∧
      Sampled m (whir lifted) a 5 True := by
  obtain ⟨_,_,_,_,_,_,w,_,_,_,_,_,bind,_,_,_,hw,eq,_,_,wp,_⟩ := ok
  exact ⟨w,eq.trans bind,wp,last_queries (a := w) (lifted := lifted)
    (by rw [eq,bind]; exact ne) hw⟩

end FormalProof4FHE.HasteBoots.HayateRustRounds
