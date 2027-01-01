module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceBorrowed

@[expose] public section
/-! A nonempty delayed slice forces the direct caller to take the group branch and to read a true Boolean from that precise call. -/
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

open HayateRustDirect (early Loaded)
abbrev groupMethod :=
  "pcs::matrix_weighted::whir::batchfold::projected::impl::deferred_witness_group"
def keyOracles (b : Bool) := if b then 12 else 8
def groupId (b : Bool) := if b then 18 else 14

theorem rotation_empty (h : Record library m direct.id a r t) (no : (r 18).tag ≠ 1) :
    ((comparisons true a).get 0).len = 0 := by
  have run : Accepts (narrow direct.code direct.guards direct.noGroup) t := by
    refine accepts_narrow (f := fun g => g.admits (eval m a r g.expr).tag) ?_ h.control
    intro g mem ok
    simp only [direct.guards,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      first | rfl | simp [Guard.admits,eval,no] at ok
  obtain ⟨c,⟨_,eq,xs⟩,_⟩ := invoked h (direct.shortCircuit run)
  exact Value.word.inj (xs.1.symm.trans (Eq.trans eq xs.2.1))

theorem switching_empty (h : Record library m key.id a r t) (no : (r 14).tag ≠ 1) :
    ((comparisons false a).get 0).len = 0 := by
  have run : Accepts (narrow key.code key.guards key.noGroup) t := by
    refine accepts_narrow (f := fun g => g.admits (eval m a r g.expr).tag) ?_ h.control
    intro g mem ok
    simp only [key.guards,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl <;>
      first | rfl | simp [Guard.admits,eval,no] at ok
  obtain ⟨c,⟨_,eq,xs⟩,_⟩ := invoked h (key.shortCircuit run)
  exact Value.word.inj (xs.1.symm.trans (Eq.trans eq xs.2.1))

theorem group_empty (h : Record library m (role b .direct16) a r t)
    (no : (r (groupId b)).tag ≠ 1) : ((comparisons b a).get 0).len = 0 := by
  cases b
  · exact switching_empty h no
  exact rotation_empty h no

theorem Span.Valid.keys {f : Span α S} (ok : f.Valid m fx b .direct16) :
    Loaded m b (params b f.call) (setup b f.call) (f.values (keyOracles b)) := by
  have h := required ok.caller
  cases b
  · obtain ⟨c,⟨r,_,args⟩,p⟩ := h.one 6 8 rfl
    exact ⟨c,p.primitive_call,args.1,args.2.1,r⟩
  obtain ⟨c,⟨r,_,args⟩,p⟩ := h.one 11 12 rfl
  exact ⟨c,p.primitive_call,args.1,args.2.1,r⟩

abbrev keyColumns := "snarks::packed_oracle::key_columns"
def oracleId (b : Bool) := if b then mainOracles.id else switchOracles.id

theorem column_source (pass : Returns library m (.body (oracleId b)) a) :
    ∃ c, m.primitive keyColumns c ∧ c.arg 0 = a.arg 0 ∧
      c.arg 1 = (a.arg 1).get (if b then 0 else 2) ∧ a.out = c.out := by
  obtain ⟨r,t,rec'⟩ := pass.record
  have plan : Follows (path [1,2,3]) t := by
    cases b
    · exact switchOracles.order (active rec')
    exact mainOracles.order (active rec')
  obtain ⟨l,mem,c,hit⟩ := present plan ⟨[],[2]⟩ (by simp [path])
  cases List.mem_singleton.mp mem
  obtain ⟨u,keep,v,here⟩ := present plan ⟨[],[3]⟩ (by simp [path])
  cases List.mem_singleton.mp keep
  obtain ⟨_,⟨ret,_,args⟩,run⟩ := invoked rec' (l := 2) ⟨_,hit,rfl⟩
  obtain ⟨_,⟨_,_,out⟩,_⟩ := invoked rec' (l := 3) ⟨_,here,rfl⟩
  cases b <;> exact ⟨_,run.primitive_call,args.1,args.2.1,out.1.trans ret⟩

theorem Span.Valid.column_call {f : Span α S} (ok : f.Valid m fx b .direct16) :
    ∃ c, m.primitive keyColumns c ∧ c.arg 0 = (params b f.call).get 2 ∧
      c.arg 1 = (if b then (setup b f.call).get 1 else setup b f.call).get (if b then 0 else 2) ∧
      f.values (keyOracles b) = c.out := by
  have h := required ok.caller
  cases b
  · obtain ⟨c,⟨r,_,args⟩,p⟩ := h.one 6 8 rfl
    obtain ⟨d,call,ps,key,out⟩ := column_source (m := m) (a := c) (b := false) p
    exact ⟨d,call,ps.trans args.1,key.trans (congrArg (·.get 2) args.2.1),Eq.trans r out⟩
  obtain ⟨c,⟨r,_,args⟩,p⟩ := h.one 11 12 rfl
  obtain ⟨d,call,ps,key,out⟩ := column_source (m := m) (a := c) (b := true) p
  exact ⟨d,call,ps.trans args.1,key.trans (congrArg (·.get 0) args.2.1),Eq.trans r out⟩

def Group (model : Model α) (params opening : Value α) (e keys late : ℕ) :=
  ∃ c, model.primitive groupMethod c ∧ c.out.tag = 1 ∧
    c.arg 0 = params ∧ c.arg 1 = opening ∧ c.arg 2 = .word e ∧
    c.arg 3 = .word keys ∧ c.arg 4 = .word late

theorem group_called (h : Record library m (role b .direct16) a r t)
    (nz : ((comparisons b a).get 0).len ≠ 0) :
    Group m ((params b a).get 0) (opening b .direct16 a)
      (early b (r (countId b .direct16)).num) (r (keyOracles b)).len
      ((comparisons b a).get 0).len := by
  have pos : (r (groupId b)).tag = 1 := by
    by_contra no
    exact nz (group_empty h no)
  have plan := required h
  cases b
  · rcases plan.either 12 14 15 rfl with fired | skipped
    · obtain ⟨c,⟨ret,_,args⟩,p⟩ := fired
      have eq : r (groupId false) = c.out := ret
      rw [eq] at pos
      exact ⟨c,p.primitive_call,pos,args.1,args.2.1,args.2.2.1,args.2.2.2.1,args.2.2.2.2.1⟩
    obtain ⟨c,⟨_,eq,xs⟩,_⟩ := skipped
    exact False.elim (nz (Value.word.inj (xs.1.symm.trans (Eq.trans eq xs.2.1))))
  rcases plan.either 17 18 19 rfl with fired | skipped
  · obtain ⟨c,⟨ret,_,args⟩,p⟩ := fired
    have eq : r (groupId true) = c.out := ret
    rw [eq] at pos
    exact ⟨c,p.primitive_call,pos,args.1,args.2.1,args.2.2.1,args.2.2.2.1,args.2.2.2.2.1⟩
  obtain ⟨c,⟨_,eq,xs⟩,_⟩ := skipped
  exact False.elim (nz (Value.word.inj (xs.1.symm.trans (Eq.trans eq xs.2.1))))

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
