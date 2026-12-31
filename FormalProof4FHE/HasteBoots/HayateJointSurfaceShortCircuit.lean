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
    rcases mem with rfl|rfl|rfl|rfl <;>
      first | rfl | simp [Guard.admits,eval,no] at ok
  obtain ⟨c,⟨_,eq,xs⟩,_⟩ := invoked h (direct.shortCircuit run)
  exact Value.word.inj (xs.1.symm.trans (Eq.trans eq xs.2.1))

theorem switching_empty (h : Record library m key.id a r t) (no : (r 14).tag ≠ 1) :
    ((comparisons false a).get 0).len = 0 := by
  have run : Accepts (narrow key.code key.guards key.noGroup) t := by
    refine accepts_narrow (f := fun g => g.admits (eval m a r g.expr).tag) ?_ h.control
    intro g mem ok
    simp only [key.guards,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl <;> first | rfl | simp [Guard.admits,eval,no] at ok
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
