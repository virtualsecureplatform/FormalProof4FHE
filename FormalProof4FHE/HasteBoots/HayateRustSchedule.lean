module
public import FormalProof4FHE.HasteBoots.HayateRustAdmission
public import FormalProof4FHE.HasteBoots.HayateStageOrder

@[expose] public section
/-!
# Registration checks along every admitted invocation

The return of the schedule check supplies the roots and layouts of
the deferred call. At the direct entry the unmodified slice is passed
as the stage list. In both batched paths we also track the test that
the accumulator slice has one element per statement.
-/
namespace FormalProof4FHE.HasteBoots.HayateRustSchedule

open HayateRustCalls HayateRustSource HayateRustFlow HayateRustEntry
open HayateRustRoles (singleGate keyId mainSlot keySlot)
open HayateRustDirect (decomp keyDigits)
open HayateRustChecks (digits)
open HayateRustDispatch (Configured)
open HayateLocations (Version)

set_option maxRecDepth 24000
set_option maxHeartbeats 3500000

variable {α : Type} {m : Model α} {a : Call α} {r : Local α}
    {t : List (Event (Call α))} {i l : Nat} {b : Bool}

abbrev checker := "snarks::virtual_schedule::checked"
abbrev extension := "algebra::extension::binomial_extension::impl::D#1"

def branch : Entry → Version
  | .general17 => .prefixed
  | _ => .fused

def gates (kind : Entry) (a : Call α) := if singleGate kind then 1 else (a.arg 2).len

def Digits (m : Model α) (b : Bool) (cfg count : Value α) :=
  if b then ∃ d, Applied m (decomp true) cfg d ∧ Applied m digits d count
  else Applied m keyDigits cfg count

structure Check (m : Model α) (b : Bool) (k : Nat) (single pre : Bool)
    (ps setup : Value α) (c : Call α) : Prop where
  source : m.primitive checker c
  dimension : c.arg 0 = (setup.get 0).get 0
  lwe : c.arg 1 = (setup.get 0).get 1
  digits : Digits m b (setup.get 0) (c.arg 2)
  degree : c.arg 3 = m.named extension
  count : c.arg 4 = .word k
  mode : c.arg 5 = .flag b
  direct : c.arg 6 = .flag single
  version : c.arg 7 = .flag pre
  rows : b = true → c.arg 8 = ((ps.get 7).get 0).get 2

def Dispatch (m : Model α) (b : Bool) (ps proof roots stages layout : Value α) :=
  ∃ d, Accepted m dispatch.id d ∧ d.arg 0 = ps ∧ d.arg 5 = proof ∧
    d.arg 2 = roots ∧ d.arg 3 = stages ∧
    d.arg 4 = (if b then .variant 1 [layout] else .variant 0 [])

def traitId (b : Bool) := if b then liftEntryTrait.id else plainEntryTrait.id

def Launched (m : Model α) (b : Bool) (ps proof roots stages layout : Value α) :=
  ∃ e, Accepted m (traitId b) e ∧ e.arg 0 = ps ∧
    e.arg (if b then 5 else 4) = proof ∧ e.arg 2 = roots ∧ e.arg 3 = stages ∧
    (b = true → e.arg 4 = layout)

def Scheduled (m : Model α) (b : Bool) (k : Nat) (single pre : Bool)
    (ps setup proof : Value α) :=
  ∃ c, Check m b k single pre ps setup c ∧
    Launched m b ps proof (c.out.get 0) (if single then c.arg 10 else c.out.get 1) (c.out.get 2)

theorem via_lift (ok : Accepted m liftEntryTrait.id a) :
    Dispatch m true (a.arg 0) (a.arg 5) (a.arg 2) (a.arg 3) (a.arg 4) := by
  obtain ⟨_,h⟩ := ok.required
  obtain ⟨c,⟨_,_,cs⟩,pass⟩ := h.one 0 1 rfl
  have impl : Accepted m liftEntry.id c := pass
  obtain ⟨_,j⟩ := impl.required
  obtain ⟨d,⟨_,_,ds⟩,acc⟩ := j.one 0 1 rfl
  have someArg : d.arg 4 = .variant 1 [c.arg 4] := ds.2.2.2.1
  have slots : c.arg 4 = a.arg 4 := cs.2.2.2.1
  rw [slots] at someArg
  exact ⟨d,acc,ds.1.trans cs.1,ds.2.2.2.2.1.trans cs.2.2.2.2.1,
    ds.2.1.trans cs.2.1,ds.2.2.1.trans cs.2.2.1,someArg⟩

theorem via_plain (ok : Accepted m plainEntryTrait.id a) (layout : Value α) :
    Dispatch m false (a.arg 0) (a.arg 4) (a.arg 2) (a.arg 3) layout := by
  obtain ⟨_,h⟩ := ok.required
  obtain ⟨c,⟨_,_,cs⟩,pass⟩ := h.one 0 1 rfl
  have impl : Accepted m plainEntry.id c := pass
  obtain ⟨_,j⟩ := impl.required
  obtain ⟨d,⟨_,_,ds⟩,acc⟩ := j.one 0 1 rfl
  exact ⟨d,acc,ds.1.trans cs.1,ds.2.2.2.2.1.trans cs.2.2.2.1,
    ds.2.1.trans cs.2.1,ds.2.2.1.trans cs.2.2.1,ds.2.2.2.1⟩

theorem Launched.sent {ps proof roots stages layout : Value α}
    (h : Launched m b ps proof roots stages layout) :
    Dispatch m b ps proof roots stages layout := by
  obtain ⟨e,pass,hp,hq,hr,hs,hl⟩ := h
  cases b
  · change e.arg 4 = _ at hq
    rw [← hp,← hq,← hr,← hs]
    exact via_plain pass _
  change e.arg 5 = _ at hq
  rw [← hp,← hq,← hr,← hs,← hl rfl]
  exact via_lift pass

theorem witness (h : Record library m i a r t) (atSite : ∃ e ∈ t, e.letter = l) :
    Invoked library m i a r l := by
  obtain ⟨e,mem,rfl⟩ := atSite
  exact ⟨e.data,(h.each e mem).2⟩

theorem required (h : Record library m i a r t) : Required library m i a r := by
  intro s mem
  obtain ⟨l,h1,c,hc⟩ := present h.order s mem
  exact ⟨l,h1,c,h.args l c hc,h.children l c hc⟩
theorem direct_check (ok : Accepted m direct.id a)
    (rotation : Configured true ((a.arg 0).get 0)) :
    Scheduled m true 1 true false ((a.arg 0).get 0) (a.arg 1)
      ((a.arg 3).get 8) := by
  obtain ⟨r,t,tr⟩ := ok.record
  have config : (((a.arg 0).get 0).get 7).tag = 1 := rotation.scheme
  have control : Accepts (narrow direct.code direct.guards direct.lifting) t := by
    refine accepts_narrow (f := fun g => g.admits (eval m a r g.expr).tag) ?_ tr.control
    intro g _ ok
    unfold direct.lifting
    split
    next eq => simpa only [eq,eval,config] using ok
    · rfl
  obtain ⟨c,⟨rc,_,cs⟩,pc⟩ := witness tr (direct.scheduled control)
  obtain ⟨v,⟨rv,_,vs⟩,pv⟩ := (required tr).one 4 5 rfl
  obtain ⟨d,⟨rd,_,ds⟩,pd⟩ := (required tr).one 5 6 rfl
  have digit : Digits m true ((a.arg 1).get 0) (c.arg 2) :=
    ⟨v.out,⟨v,pv.primitive_call,vs.1,rfl⟩,⟨d,pd.primitive_call,ds.1.trans rv,
      rd.symm.trans cs.2.2.1.symm⟩⟩
  refine ⟨c,⟨pc.primitive_call,cs.1,cs.2.1,digit,cs.2.2.2.1,cs.2.2.2.2.1,
    cs.2.2.2.2.2.1,cs.2.2.2.2.2.2.1,cs.2.2.2.2.2.2.2.1,fun _ => cs.2.2.2.2.2.2.2.2.1⟩,?_⟩
  obtain ⟨x,⟨_,_,xs⟩,pass⟩ := witness tr (direct.layouts control)
  have roots : x.arg 2 = c.out.get 0 := xs.2.1.trans (congrArg (·.get 0) rc)
  have stages : x.arg 3 = c.arg 10 := xs.2.2.1.trans cs.2.2.2.2.2.2.2.2.2.2.1.symm
  have layout : x.arg 4 = c.out.get 2 := xs.2.2.2.1.trans (congrArg (·.get 2) rc)
  have params : x.arg 0 = (a.arg 0).get 0 := xs.1
  have proof : x.arg 5 = (a.arg 3).get 8 := xs.2.2.2.2.1
  exact ⟨x,pass,params,proof,roots,stages,fun _ => layout⟩

theorem batch_check (ok : Accepted m fused.id a)
    (rotation : Configured true ((a.arg 0).get 0)) :
    Scheduled m true (a.arg 2).len false false ((a.arg 0).get 0) (a.arg 1)
      ((a.arg 3).get 8) := by
  obtain ⟨r,t,tr⟩ := ok.record
  have config : (((a.arg 0).get 0).get 7).tag = 1 := rotation.scheme
  have control : Accepts (narrow fused.code fused.guards fused.lifting) t := by
    refine accepts_narrow (f := fun g => g.admits (eval m a r g.expr).tag) ?_ tr.control
    intro g _ ok
    unfold fused.lifting
    split
    next eq => simpa only [eq,eval,config] using ok
    · rfl
  obtain ⟨c,⟨rc,_,cs⟩,pc⟩ := witness tr (fused.scheduled control)
  obtain ⟨v,⟨rv,_,vs⟩,pv⟩ := witness tr (fused.decomposed control)
  obtain ⟨d,⟨rd,_,ds⟩,pd⟩ := witness tr (fused.numDigits control)
  have digit : Digits m true ((a.arg 1).get 0) (c.arg 2) :=
    ⟨v.out,⟨v,pv.primitive_call,vs.1,rfl⟩,⟨d,pd.primitive_call,ds.1.trans rv,
      rd.symm.trans cs.2.2.1.symm⟩⟩
  refine ⟨c,⟨pc.primitive_call,cs.1,cs.2.1,digit,cs.2.2.2.1,cs.2.2.2.2.1,
    cs.2.2.2.2.2.1,cs.2.2.2.2.2.2.1,cs.2.2.2.2.2.2.2.1,fun _ => cs.2.2.2.2.2.2.2.2.1⟩,?_⟩
  obtain ⟨x,⟨_,_,xs⟩,pass⟩ := witness tr (fused.layouts control)
  have roots : x.arg 2 = c.out.get 0 := xs.2.1.trans (congrArg (·.get 0) rc)
  have stages : x.arg 3 = c.out.get 1 := xs.2.2.1.trans (congrArg (·.get 1) rc)
  have layout : x.arg 4 = c.out.get 2 := xs.2.2.2.1.trans (congrArg (·.get 2) rc)
  have params : x.arg 0 = (a.arg 0).get 0 := xs.1
  have proof : x.arg 5 = (a.arg 3).get 8 := xs.2.2.2.2.1
  exact ⟨x,pass,params,proof,roots,stages,fun _ => layout⟩

theorem prefix_check (ok : Accepted m prefixed.id a)
    (rotation : Configured true ((a.arg 0).get 0)) :
    Scheduled m true (a.arg 2).len false true ((a.arg 0).get 0) (a.arg 1)
      ((a.arg 3).get 7) := by
  obtain ⟨r,t,tr⟩ := ok.record
  have config : (((a.arg 0).get 0).get 7).tag = 1 := rotation.scheme
  have control : Accepts (narrow prefixed.code prefixed.guards prefixed.lifting) t := by
    refine accepts_narrow (f := fun g => g.admits (eval m a r g.expr).tag) ?_ tr.control
    intro g _ ok
    unfold prefixed.lifting
    split
    next eq => simpa only [eq,eval,config] using ok
    · rfl
  obtain ⟨c,⟨rc,_,cs⟩,pc⟩ := witness tr (prefixed.scheduled control)
  obtain ⟨v,⟨rv,_,vs⟩,pv⟩ := witness tr (prefixed.decomposed control)
  obtain ⟨d,⟨rd,_,ds⟩,pd⟩ := witness tr (prefixed.numDigits control)
  have digit : Digits m true ((a.arg 1).get 0) (c.arg 2) :=
    ⟨v.out,⟨v,pv.primitive_call,vs.1,rfl⟩,⟨d,pd.primitive_call,ds.1.trans rv,
      rd.symm.trans cs.2.2.1.symm⟩⟩
  refine ⟨c,⟨pc.primitive_call,cs.1,cs.2.1,digit,cs.2.2.2.1,cs.2.2.2.2.1,
    cs.2.2.2.2.2.1,cs.2.2.2.2.2.2.1,cs.2.2.2.2.2.2.2.1,fun _ => cs.2.2.2.2.2.2.2.2.1⟩,?_⟩
  obtain ⟨x,⟨_,_,xs⟩,pass⟩ := witness tr (prefixed.layouts control)
  have roots : x.arg 2 = c.out.get 0 := xs.2.1.trans (congrArg (·.get 0) rc)
  have stages : x.arg 3 = c.out.get 1 := xs.2.2.1.trans (congrArg (·.get 1) rc)
  have layout : x.arg 4 = c.out.get 2 := xs.2.2.2.1.trans (congrArg (·.get 2) rc)
  have params : x.arg 0 = (a.arg 0).get 0 := xs.1
  have proof : x.arg 5 = (a.arg 3).get 7 := xs.2.2.2.2.1
  exact ⟨x,pass,params,proof,roots,stages,fun _ => layout⟩

theorem key_check (ok : Accepted m key.id a) :
    Scheduled m false 1 true false ((a.arg 1).get 0) (a.arg 2)
      ((a.arg 6).get 5) := by
  obtain ⟨r,t,tr⟩ := ok.record
  have control : Accepts key.code t := by
    apply accepts_widen _ tr.control
    intro e h
    exact (List.mem_filter.mp h).1
  obtain ⟨c,⟨rc,_,cs⟩,pc⟩ := witness tr (key.scheduled control)
  obtain ⟨d,⟨rd,_,ds⟩,pd⟩ := (required tr).one 2 3 rfl
  have digit : Digits m false ((a.arg 2).get 0) (c.arg 2) :=
    ⟨d,pd.primitive_call,ds.1,rd.symm.trans cs.2.2.1.symm⟩
  refine ⟨c,⟨pc.primitive_call,cs.1,cs.2.1,digit,cs.2.2.2.1,cs.2.2.2.2.1,
    cs.2.2.2.2.2.1,cs.2.2.2.2.2.2.1,cs.2.2.2.2.2.2.2.1,by simp⟩,?_⟩
  obtain ⟨x,⟨_,_,xs⟩,pass⟩ := (required tr).one 13 16 rfl
  have roots : x.arg 2 = c.out.get 0 := xs.2.1.trans (congrArg (·.get 0) rc)
  have stages : x.arg 3 = c.arg 10 := xs.2.2.1.trans cs.2.2.2.2.2.2.2.2.2.2.1.symm
  have params : x.arg 0 = (a.arg 1).get 0 := xs.1
  have proof : x.arg 4 = (a.arg 6).get 5 := xs.2.2.2.1
  exact ⟨x,pass,params,proof,roots,stages,by simp⟩

theorem batch_key (ok : Accepted m keyBatch.id a) :
    Scheduled m false (a.arg 3).len false false ((a.arg 1).get 0) (a.arg 2)
      ((a.arg 6).get 5) := by
  obtain ⟨r,t,tr⟩ := ok.record
  have control : Accepts keyBatch.code t := by
    apply accepts_widen _ tr.control
    intro e h
    exact (List.mem_filter.mp h).1
  obtain ⟨c,⟨rc,_,cs⟩,pc⟩ := witness tr (keyBatch.scheduled control)
  obtain ⟨d,⟨rd,_,ds⟩,pd⟩ := witness tr (keyBatch.numDigits control)
  have digit : Digits m false ((a.arg 2).get 0) (c.arg 2) :=
    ⟨d,pd.primitive_call,ds.1,rd.symm.trans cs.2.2.1.symm⟩
  refine ⟨c,⟨pc.primitive_call,cs.1,cs.2.1,digit,cs.2.2.2.1,cs.2.2.2.2.1,
    cs.2.2.2.2.2.1,cs.2.2.2.2.2.2.1,cs.2.2.2.2.2.2.2.1,by simp⟩,?_⟩
  obtain ⟨x,⟨_,_,xs⟩,pass⟩ := (required tr).one 12 15 rfl
  have roots : x.arg 2 = c.out.get 0 := xs.2.1.trans (congrArg (·.get 0) rc)
  have stages : x.arg 3 = c.out.get 1 := xs.2.2.1.trans (congrArg (·.get 1) rc)
  have params : x.arg 0 = (a.arg 1).get 0 := xs.1
  have proof : x.arg 4 = (a.arg 6).get 5 := xs.2.2.2.1
  exact ⟨x,pass,params,proof,roots,stages,by simp⟩
theorem gates_match (kind : Entry) (ok : Accepted m kind.inner a)
    (multi : singleGate kind = false) : ((a.arg 3).get 3).len = (a.arg 2).len := by
  obtain ⟨r,t,h⟩ := ok.record
  by_contra ne
  cases kind
  · contradiction
  · have tests := fused.tests (f := fun g => g.admits (eval m a r g.expr).tag) h.control
    have pass := tests 7 (by decide)
      ⟨23,25,.unequal (.length (.field 3 (.arg 3))) (.length (.arg 2)),false,[1]⟩ rfl
    simp [Guard.admits,eval,Value.num,Value.tag,ne] at pass
  · have tests := prefixed.tests (f := fun g => g.admits (eval m a r g.expr).tag) h.control
    have pass := tests 7 (by decide)
      ⟨83,86,.unequal (.length (.field 3 (.arg 3))) (.length (.arg 2)),false,[1]⟩ rfl
    simp [Guard.admits,eval,Value.num,Value.tag,ne] at pass

theorem scheduling (kind : Entry) (ok : Accepted m kind.inner a)
    (rotation : Configured true ((a.arg 0).get 0)) :
    Scheduled m true (gates kind a) (singleGate kind) (decide (branch kind = .prefixed))
      ((a.arg 0).get 0) (a.arg 1) ((a.arg 3).get (mainSlot kind)) ∧
    Scheduled m false (gates kind a) (singleGate kind) false
      (((a.arg 0).get 8).get 0) ((a.arg 1).get 2) (((a.arg 3).get (keySlot kind)).get 5) := by
  constructor
  · cases kind
    · exact direct_check ok rotation
    · exact batch_check ok rotation
    · exact prefix_check ok rotation
  obtain ⟨c,pass,ps,setup,proof,acc⟩ := HayateRustRoles.switching kind ok
  rw [← ps,← setup,← proof]
  by_cases single : singleGate kind = true
  · rw [single] at pass
    simpa only [gates,single,↓reduceIte] using! key_check (a := c) pass
  · have batched := Bool.eq_false_iff.mpr single
    rw [batched] at pass
    have passed := batch_key (a := c) (m := m) pass
    rw [acc,gates_match kind ok batched] at passed
    simpa only [gates,batched,Bool.false_eq_true,↓reduceIte] using! passed

end FormalProof4FHE.HasteBoots.HayateRustSchedule
