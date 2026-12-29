module
public import FormalProof4FHE.HasteBoots.HayateRustRounds

@[expose] public section
/-!
# WHIR coset queries on the release path

The sampler, ranking call and extension verification use the same single-assignment
locals. The printed MIR distinguishes the previous root from the newly posted
one. All offsets and shift widths are interpreted with release usize arithmetic.
-/
namespace FormalProof4FHE.HasteBoots.HayateRustQueries
open HayateRustFlow HayateRustCalls HayateRustSource HayateRustOpening HayateRustRounds

set_option maxHeartbeats 2400000
set_option maxRecDepth 24000

variable {α : Type} {m : Model α} {a : Call α} {b : Bool}

abbrev rankMethod := "pcs::whir::ranked_queries"
abbrev sub := wrappingSub
abbrev shift := wrappingShift 1

structure Input (α : Type) where
  params : Value α
  context : Value α
  round : Nat
  root : Value α
  opening : Value α

def Input.factor (u : Input α) := ((u.params.get 2).get u.round).num
def Input.height (u : Input α) := sub (domainBits u.params u.round) u.factor
def Input.count (u : Input α) := (u.params.get 4).get u.round

def prior (p : Value α) (index : Nat) := (p.get index).get 0

def step (i : Nat) (msg ps params ctx : Value α) : Input α :=
  ⟨params,(ctx.get 0).get 0,sub i 1,prior ps (sub i 2),msg.get 4⟩

def fromStep (a : Call α) : Input α :=
  let args := a.arg 1
  step (args.get 0).num (args.get 1) (args.get 4) (args.get 5) (args.get 6)

def finalSlot (b : Bool) := if b then 11 else 9

def finalInput (b : Bool) (p params ctx : Value α) : Input α :=
  let r := sub (params.get 2).len 1
  ⟨params,ctx,r,prior (p.get (roundList b)) (sub r 1),p.get (finalSlot b)⟩

def localContext (b : Bool) (r : Local α) := r (if b then 27 else 9)

def maskSlot (b : Bool) : Nat := if b then 13 else 3

def roundTables (b : Bool) (a : Call α) (r : Local α) : Value α :=
  .fields [localContext b r,r (if b then 10 else 9),r 1,
    (a.arg 4).get (if b then 7 else 5),(a.arg 4).get (if b then 8 else 6),
    if b then (r 34).get 0 else .fields [],.flag b]

def roundInput (b : Bool) (a : Call α) (r : Local α) : Value α :=
  .fields [roundTables b a r,(a.arg 4).get (maskSlot b),if b then r 19 else (r 18).get 0]

def fromFinal (b : Bool) (a : Call α) (r : Local α) : Input α :=
  finalInput b (a.arg 4) (base b (a.arg 0)) (localContext b r)

structure Request (u : Input α) (q : Call α) : Prop where
  blocks : q.arg 1 = .word (shift u.height)
  count : q.arg 2 = u.count

structure Check (u : Input α) (indices : Value α) (c : Call α) : Prop where
  context : c.arg 0 = u.context
  index : c.arg 1 = .word u.round
  root : c.arg 2 = u.root
  depth : c.arg 3 = .word u.height
  size : c.arg 4 = .word (shift u.factor)
  keys : c.arg 5 = indices
  proof : c.arg 6 = u.opening

def Path (m : Model α) (u : Input α) (t : List (Event (Call α))) (site : Nat) (later : Prop) :=
  ∃ q rank, (⟨site,true,q⟩ : Event (Call α)) ∈ t ∧ m.primitive queryMethod q ∧ Request u q ∧
    (⟨6,true,rank⟩ : Event (Call α)) ∈ t ∧ m.primitive rankMethod rank ∧ rank.arg 0 = q.out ∧
    (later → ∃ c, (⟨7,true,c⟩ : Event (Call α)) ∈ t ∧ m.primitive extensionMethod c ∧
      Check u (rank.out.get 0) c)

variable {r : Local α} {t : List (Event (Call α))} {q c : Call α}

private theorem required {fn stage label : Nat}
    (h : Record library m fn a r t)
    (pos : ((library fn).plan[stage]?).map Stage.must = some [label]) :
    ∃ c, (⟨label,true,c⟩ : Event (Call α)) ∈ t := by
  cases ht : (library fn).plan[stage]? with
  | none => rw [ht] at pos; cases pos
  | some st =>
    rw [ht] at pos
    have one : st.must = [label] := Option.some.inj pos
    obtain ⟨l,hl,c,hc⟩ := present h.order st (List.mem_of_getElem? ht)
    rw [one] at hl
    obtain rfl := List.mem_singleton.mp hl
    exact ⟨c,hc⟩

theorem intermediate {later : Prop} (sample : Sampled m (stepId b) a 4 later) :
    ∃ r t, Record library m (stepId b) a r t ∧ Path m (fromStep a) t 4 later := by
  obtain ⟨r,t,q,h,hq,op,check⟩ := sample
  obtain ⟨z,hz⟩ := required (stage := 4) (label := 6) h (by cases b <;> rfl)
  obtain ⟨out,_,x⟩ := h.args _ _ hq
  obtain ⟨out',_,y⟩ := h.args _ _ hz
  have hs := (h.children _ _ hz).primitive_call
  have out : r 4 = q.out := by cases b <;> exact out
  have out' : r 6 = z.out := by cases b <;> exact out'
  refine ⟨r,t,h,q,z,hq,op,?_,hz,?_,?_,?_⟩
  · cases b <;> exact ⟨x.1,x.2.1⟩
  · cases b <;> exact hs
  · rw [← out]
    cases b <;> exact y.1
  · intro later
    obtain ⟨c,hc,call⟩ := check later
    obtain ⟨_,_,a⟩ := h.args _ _ hc
    refine ⟨c,hc,call,?_⟩
    rw [← out']
    cases b <;> exact ⟨a.1,a.2.1,a.2.2.1,a.2.2.2.1,a.2.2.2.2.1,a.2.2.2.2.2.1,a.2.2.2.2.2.2.1⟩

def startSlot (b : Bool) : Nat := if b then 36 else 19

structure Visit (b : Bool) (a : Call α) (r : Local α) (d : Call α) : Prop where
  rounds : d.arg 0 = (a.arg 4).get (roundList b)
  factors : d.arg 1 = (base b (a.arg 0)).get 2
  beep : d.arg 2 = (base b (a.arg 0)).get 8
  parameters : d.arg 3 = base b (a.arg 0)
  context : d.arg 4 = roundInput b a r
  start : d.arg 6 = r (startSlot b)
  result : d.out = r 3

theorem Visit.extensionContext {d : Call α} (h : Visit b a r d) :
    ((d.arg 4).get 0).get 0 = localContext b r := by
  rw [h.context]; rfl

theorem last (sample : Sampled m (whir b) a 5 True) :
    ∃ r t d, Record library m (whir b) a r t ∧
      (⟨3,true,d⟩ : Event (Call α)) ∈ t ∧ m.primitive (visit b) d ∧ Visit b a r d ∧
      Path m (fromFinal b a r) t 5 True := by
  obtain ⟨r,t,q,h,hq,op,check⟩ := sample
  obtain ⟨d,hd⟩ := required (stage := 2) (label := 3) h (by cases b <;> rfl)
  obtain ⟨z,hz⟩ := required (stage := 5) (label := 6) h (by cases b <;> rfl)
  obtain ⟨ret,_,u⟩ := h.args _ _ hd
  obtain ⟨out,_,x⟩ := h.args _ _ hq
  obtain ⟨out',_,y⟩ := h.args _ _ hz
  have hs := (h.children _ _ hz).primitive_call
  have hv := (h.children _ _ hd).primitive_call
  have out : r 5 = q.out := by cases b <;> exact out
  have out' : r 6 = z.out := by cases b <;> exact out'
  refine ⟨r,t,d,h,hd,?_,?_,q,z,hq,op,?_,hz,?_,?_,?_⟩
  · cases b <;> exact hv
  · cases b <;> exact ⟨u.1,u.2.1,u.2.2.1,u.2.2.2.1,u.2.2.2.2.1,u.2.2.2.2.2.1,Eq.symm ret⟩
  · cases b <;> exact ⟨x.1,x.2.1⟩
  · cases b <;> exact hs
  · rw [← out]
    cases b <;> exact y.1
  · intro later
    obtain ⟨c,hc,call⟩ := check later
    obtain ⟨_,_,a⟩ := h.args _ _ hc
    refine ⟨c,hc,call,?_⟩
    rw [← out']
    cases b <;> exact ⟨a.1,a.2.1,a.2.2.1,a.2.2.2.1,a.2.2.2.2.1,a.2.2.2.2.2.1,a.2.2.2.2.2.2.1⟩

end FormalProof4FHE.HasteBoots.HayateRustQueries
