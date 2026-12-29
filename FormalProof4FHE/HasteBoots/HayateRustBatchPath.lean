module
public import FormalProof4FHE.HasteBoots.HayateRustOrdinary
public import FormalProof4FHE.HasteBoots.HayateRustFold

@[expose] public section
/-!
# The accepted BatchFold call sequence

Both branches bind the same row coin, claim, sumcheck and terminal
opening through the actual return registers. The final callee receives
the point returned by the sumcheck and consumes the rest of the frame.
-/
namespace FormalProof4FHE.HasteBoots.HayateRustBatchPath

open HayateRustFlow HayateRustCalls HayateRustSource HayateRustEntry HayateRustOpening
open HayateRustRounds HayateRustChain HayateRustRun HayateRustOrdinary
open HayateRustDispatch (foldId)
open HayateRustFold (coeffIndex gammaIndex rhoIndex tablesIndex)

set_option maxHeartbeats 2800000
set_option maxRecDepth 26000

variable {α S : Type} {m : Model α} {a : Call α} {r : Local α}
    {t : List (Event (Call α))} {b : Bool} {fx : Effects α S} {x y : S}

def rowName (b : Bool) :=
  if b then "LiftWHIR sparse BatchFold row v1" else "WHIR plain sparse BatchFold table v1"

def rows (b : Bool) (a : Call α) := (a.arg (endpoint b)).get (claimsField b)
def pairs (b : Bool) (a : Call α) := (a.arg (endpoint b)).get (coeffIndex b)
def polynomial (b : Bool) (a : Call α) := (a.arg (endpoint b)).get (openingField b)
def degree (b : Bool) (a : Call α) := (base b (a.arg 1)).get 0
def bits (b : Bool) (a : Call α) : Value α :=
  if b then .word (wrappingSub ((a.arg 0).get 0).num ((a.arg 1).get 1).num)
  else (a.arg 0).get 0

abbrev terminalMethod := "pcs::matrix_weighted::whir::batchfold::sparse_terminal"
abbrev weightMethod := "pcs::matrix_weighted::whir::batchfold::sparse_weights"
def width (b : Bool) := if b then 3 else 4
def gamma (b : Bool) := if b then 4 else 2
def cells (b : Bool) := if b then 2 else 1
def canon (b : Bool) := if b then 7 else 6

abbrev sizesMethod := "pcs::matrix_weighted::whir::batchfold::verify_opening_sizes"

def heightsPlan (b : Bool) : Plan := if b then [⟨[],[10]⟩] else []

def Heights (fx : Effects α S) (b : Bool) (a : Call α) (x y : S) :=
  if b then ∃ d, fx.leaf sizesMethod d x y ∧ d.arg 0 = rows true a ∧ d.arg 1 = a.arg 5
  else x = y

def Header (fx : Effects α S) (b : Bool) (a : Call α) (x y : S) :=
  ∃ t u c d, fx.leaf "mir::dimension" c x t ∧ fx.leaf "mir::dimension" d t u ∧
    Heights fx b a u y ∧
    Value.word (pairs b a).len = degree b a ∧ (rows b a).len = (a.arg (tablesIndex b)).len

def Draw (fx : Effects α S) (b : Bool) (r : Local α) (x y : S) :=
  ∃ c, fx.leaf challenge c x y ∧ c.arg 1 = label (rowName b) ∧ r 3 = c.out

def Statement (fx : Effects α S) (b : Bool) (a : Call α) (r : Local α) (x y : S) :=
  ∃ c, fx.leaf (statement b) c x y ∧ r 4 = c.out ∧
    c.arg 0 = a.arg 4 ∧ (b = true → c.arg 1 = a.arg 5) ∧
    c.arg (cells b) = a.arg (if b then 6 else 5) ∧
    c.arg (width b) = (a.arg 0).get 1 ∧ c.arg (gamma b) = a.arg (gammaIndex b) ∧
    c.arg (rhoIndex b) = r 3

def Point (m : Model α) (fx : Effects α S) (b : Bool) (a : Call α) (r : Local α) (x y : S) :=
  ∃ c, Run library m fx (.body variablePoint.id) c x y ∧
    r 5 = c.out ∧ c.arg 1 = (r 4).get 1 ∧ c.arg 2 = pairs b a

def Factors (m : Model α) (fx : Effects α S) (b : Bool) (a : Call α) (r : Local α) (x y : S) :=
  ∃ c, Run library m fx (.body stageWeights.id) c x y ∧
    r 6 = c.out ∧ c.arg 0 = a.arg 0 ∧ c.arg 1 = a.arg 4 ∧ c.arg 2 = a.arg (canon b) ∧
    c.arg 3 = a.arg (gammaIndex b) ∧ c.arg 4 = (r 5).get 0 ∧
    c.arg 5 = bits b a ∧ c.arg 6 = degree b a

def Terminal (fx : Effects α S) (b : Bool) (a : Call α) (r : Local α) (x y : S) :=
  ∃ c, fx.leaf terminalMethod c x y ∧ r 7 = c.out ∧ c.arg 0 = (r 4).get 0 ∧
    c.arg 1 = r 6 ∧ c.arg 2 = .flag b ∧ c.arg (if b then 3 else 4) = rows b a ∧
    c.arg (if b then 4 else 3) = .fields []

def Equal (m : Model α) (fx : Effects α S) (r : Local α) (x y : S) :=
  ∃ c, Run library m fx (.foreign HayateRustOpening.compare) c x y ∧
    c.arg 0 = r 7 ∧ c.arg 1 = (r 5).get 1

structure Passed (b : Bool) (a w : Call α) (r : Local α) : Prop where
  parameters : w.arg 0 = a.arg 1
  commitments : w.arg 2 = a.arg 3
  values : w.arg 3 = rows b a
  proof : w.arg 4 = polynomial b a
  noMask : PlainArgs b w
  closure : w.arg (if b then 6 else 7) = .fields [(r 5).get 0,a.arg 1]

def Path (m : Model α) (fx : Effects α S) (b : Bool) (a : Call α) (r : Local α)
    (x z y : S) (w : Call α) :=
  ∃ d₁ d₂ d₃ d₄ d₅ d₆, Header fx b a x d₁ ∧ Draw fx b r d₁ d₂ ∧
    Statement fx b a r d₂ d₃ ∧ Point m fx b a r d₃ d₄ ∧
    Factors m fx b a r d₄ d₅ ∧ Terminal fx b a r d₅ d₆ ∧ Equal m fx r d₆ z ∧
    Passed b a w r ∧ Run library m fx (.body (whir b)) w z y
theorem inner (run : Child library m fx (foldId b) a r t 9 x y) :
    ∃ w, Passed b a w r ∧ Run library m fx (.body (whir b)) w x y := by
  obtain ⟨v,_,⟨_,_,args⟩,h⟩ := run
  have prog : Run library m fx (.body (wrapper b)) v x y := by cases b <;> exact h
  obtain ⟨_,_,rec',next⟩ := decompose prog
  have ch : Chain _ [⟨[],[1]⟩] x y := next _ (by cases b <;> exact rec'.order)
  obtain ⟨last,⟨w,_,⟨_,_,s⟩,call⟩,done⟩ := ch.next
  rw [← done.done]
  cases b
  · exact ⟨w,⟨s.1.trans args.1,s.2.1.trans args.2.1,s.2.2.1.trans args.2.2.1,
      s.2.2.2.1.trans args.2.2.2.1,⟨s.2.2.2.2.2.1,fun _ => s.2.2.2.2.1⟩,
      s.2.2.2.2.2.2.1.trans args.2.2.2.2.1⟩,call⟩
  · exact ⟨w,⟨s.1.trans args.1,s.2.1.trans args.2.1,s.2.2.1.trans args.2.2.1,
      s.2.2.2.1.trans args.2.2.2.1,⟨s.2.2.2.2.1,by simp⟩,
      s.2.2.2.2.2.1.trans args.2.2.2.2.1⟩,call⟩
theorem path (run : Run library m fx (.body (foldId b)) a x y) :
    ∃ r z w, Path m fx b a r x z y w := by
  obtain ⟨r,t,record,order⟩ := decompose run
  have steps : Chain _ (⟨[],[1]⟩ :: ⟨[],[2]⟩ :: (heightsPlan b ++
      [⟨[],[3]⟩,⟨[],[4]⟩,⟨[],[5]⟩,⟨[],[6]⟩,⟨[],[7]⟩,⟨[],[8]⟩,⟨[],[9]⟩])) x y := order _ (by
    cases b
    · exact batchFoldPlain.order (full record.control)
    · exact batchFold.order (full record.control))
  obtain ⟨d₀,⟨n,_,⟨_,s₀,s⟩,count⟩,steps⟩ := steps.next
  obtain ⟨u₁,⟨l,_,⟨_,t₀,ts⟩,tabs⟩,steps⟩ := steps.next
  obtain ⟨d₁,checked,steps⟩ := steps.split
  have sizes : Heights fx b a u₁ d₁ := by
    cases b
    · exact checked.done
    · obtain ⟨v,⟨d,_,⟨_,_,args⟩,z⟩,tail⟩ := checked.next
      rw [tail.done] at z
      exact ⟨d,leaf z,args.1,args.2.1⟩
  obtain ⟨d₂,⟨x',_,⟨rf,_,label'⟩,draw⟩,steps⟩ := steps.next
  obtain ⟨d₃,⟨u,_,⟨ru,_,us⟩,claim⟩,steps⟩ := steps.next
  obtain ⟨d₄,⟨pt,_,⟨rp,_,ps⟩,point'⟩,steps⟩ := steps.next
  obtain ⟨d₅,⟨q,_,⟨rq,_,qs⟩,factors⟩,steps⟩ := steps.next
  obtain ⟨d₆,⟨v,_,⟨rv,_,vs⟩,eq⟩,steps⟩ := steps.next
  obtain ⟨z,⟨c,_,⟨_,_,cs⟩,term⟩,steps⟩ := steps.next
  obtain ⟨f,next,tail⟩ := steps.next
  obtain ⟨w,passed,called⟩ := inner (b := b) next
  rw [tail.done] at called
  refine ⟨r,z,w,d₁,d₂,d₃,d₄,d₅,d₆,?_,?_,?_,?_,?_,?_,?_,passed,called⟩
  · cases b <;> exact ⟨d₀,u₁,n,l,leaf count,leaf tabs,sizes,s.1.symm.trans (Eq.trans s₀ s.2.1),
      Value.word.inj (ts.1.symm.trans (Eq.trans t₀ ts.2.1))⟩
  · cases b <;> exact ⟨x',leaf draw,label'.1,rf⟩
  · cases b
    · exact ⟨u,leaf claim,ru,us.1,by simp,us.2.1,us.2.2.2.2.1,us.2.2.1,us.2.2.2.1⟩
    · exact ⟨u,leaf claim,ru,us.1,fun _ => us.2.1,us.2.2.1,us.2.2.2.1,
        us.2.2.2.2.1,us.2.2.2.2.2.1⟩
  · cases b <;> exact ⟨pt,point',rp,ps.1,ps.2.1⟩
  · cases b <;> exact ⟨q,factors,rq,qs.1,qs.2.1,qs.2.2.1,qs.2.2.2.1,
      qs.2.2.2.2.1,qs.2.2.2.2.2.1,qs.2.2.2.2.2.2.1⟩
  · cases b
    · exact ⟨v,leaf eq,rv,vs.1,vs.2.1,vs.2.2.1,vs.2.2.2.2.1,vs.2.2.2.1⟩
    · exact ⟨v,leaf eq,rv,vs.1,vs.2.1,vs.2.2.1,vs.2.2.2.1,vs.2.2.2.2.1⟩
  · cases b <;> exact ⟨c,term,cs.1,cs.2.1⟩
end FormalProof4FHE.HasteBoots.HayateRustBatchPath
