module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceRoute

@[expose] public section
/-! The rows, roots, stages, layout and proof passed to the projected verifier come from the same schedule check in that role. -/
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

open HayateRustSchedule (checker extension)

abbrev verifyProjected := "pcs::matrix_weighted::whir::batchfold::projected::impl::verify_deferred"
def traitId (b : Bool) := if b then liftEntry.id else plainEntry.id

def prefixed : Entry → Bool
  | .general17 => true
  | _ => false

def rootResult (b : Bool) (k : Entry) := offset b k (26,21,28) (21,21)
def stageId (b : Bool) (k : Entry) := offset b k (17,20,27) (13,20)

structure Fields (m : Model α) (b : Bool) (k : Entry) (a c : Call α)
    (r : Local α) : Prop where
  ring : c.arg 0 = ((setup b a).get 0).get 0
  lwe : c.arg 1 = ((setup b a).get 0).get 1
  digits : c.arg 2 = r (countId b k)
  degree : c.arg 3 = m.named extension
  count : c.arg 4 = .word (gates b k a)
  mode : c.arg 5 = .flag b
  solo : c.arg 6 = .flag (singleGate k)
  prefixFlag : c.arg 7 = .flag (b && prefixed k)
  listed : c.arg 9 = r (rootResult b k)
  assembled : c.arg 10 = r (stageId b k)
  rows : b = true → c.arg 8 = (((((params b a).get 0).get 0).get 7).get 0).get 2

def Dispatched (m : Model α) (fx : Effects α S) (b : Bool) (k : Entry)
    (a c : Call α) (x y : S) :=
  ∃ d, d.arg 0 = (params b a).get 0 ∧ d.arg 5 = opening b k a ∧
    d.arg 2 = c.out.get 0 ∧
    d.arg 3 = (if singleGate k then c.arg 10 else c.out.get 1) ∧
    d.arg 4 = (if b then .variant 1 [c.out.get 2] else .variant 0 []) ∧
    Run library m fx (.foreign verifyProjected) d x y

theorem forwarded (run : Run library m fx (.body (traitId b)) a x y) :
    ∃ d, d.arg 0 = a.arg 0 ∧ d.arg 1 = a.arg 1 ∧ d.arg 5 = a.arg (if b then 5 else 4) ∧
      d.arg 2 = a.arg 2 ∧ d.arg 3 = a.arg 3 ∧
      d.arg 4 = (if b then .variant 1 [a.arg 4] else .variant 0 []) ∧
      Run library m fx (.foreign verifyProjected) d x y := by
  obtain ⟨r,t,tr,seq⟩ := decompose run
  have order : Follows (path [1]) t := by cases b <;> exact tr.order
  obtain ⟨_,⟨c,_,⟨_,_,cs⟩,call⟩,done⟩ := (seq _ order).next
  rw [← done.done]
  cases b <;> exact ⟨c,cs.1,cs.2.1,cs.2.2.2.2.2.1,
    cs.2.2.1,cs.2.2.2.1,cs.2.2.2.2.1,call⟩

def preparation (b : Bool) (k : Entry) := (beforeOpening b k).dropLast

theorem last_check :
    beforeOpening b k = preparation b k ++ path [checkId b k] := by
  cases b <;> cases k <;> rfl

theorem scheduled (check : At m fx b k a r t (checkId b k) z x)
    (op : At m fx b k a r t (openId b k) x y) :
    ∃ c, Fields m b k a c r ∧ Run library m fx (.foreign checker) c z x ∧
      Dispatched m fx b k a c x y := by
  obtain ⟨c,_,⟨out,_,cs⟩,pass⟩ := check
  obtain ⟨e,_,⟨_,_,args⟩,run⟩ := op
  have trait : Run library m fx (.body (traitId b)) e x y := by
    cases b <;> cases k <;> exact run
  obtain ⟨d,hp,_,hq,hr,hs,hl,call⟩ := forwarded trait
  refine ⟨c,?_,?_,d,?_,?_,?_,?_,?_,call⟩
  · cases b <;> cases k <;>
      refine ⟨cs.1,cs.2.1,cs.2.2.1,cs.2.2.2.1,cs.2.2.2.2.1,
        cs.2.2.2.2.2.1,cs.2.2.2.2.2.2.1,cs.2.2.2.2.2.2.2.1,cs.2.2.2.2.2.2.2.2.2.1,
        cs.2.2.2.2.2.2.2.2.2.2.1,?_⟩
    all_goals first | exact fun _ => cs.2.2.2.2.2.2.2.2.1 | simp
  · cases b <;> cases k <;> exact pass
  · cases b <;> cases k <;> exact hp.trans args.1
  · cases b
    · cases k <;> exact hq.trans args.2.2.2.1
    cases k <;> exact hq.trans args.2.2.2.2.1
  · cases b <;> cases k <;>
      exact hr.trans (args.2.1.trans (congrArg (·.get 0) out))
  · cases b <;> cases k
    all_goals first
      | exact hs.trans (args.2.2.1.trans (congrArg (·.get 1) out))
      | exact hs.trans (args.2.2.1.trans cs.2.2.2.2.2.2.2.2.2.2.1.symm)
  · cases b
    · exact hl
    cases k <;> (
      have eq : e.arg 4 = c.out.get 2 := args.2.2.2.1.trans (congrArg (·.get 2) out)
      rw [← eq]
      exact hl)

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
