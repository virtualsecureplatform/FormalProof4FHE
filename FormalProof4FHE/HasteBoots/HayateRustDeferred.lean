module
public import FormalProof4FHE.HasteBoots.HayateRustBatchPath

@[expose] public section
/-!
# The deferred caller of BatchFold

The successful branch fixes its input proof, registered stages, flattened
evaluations and transcript. The observer result comes from the same call
frame as the branch using it. The two gamma readers and the two WHIR
verifiers have distinct return registers in the release graph.
-/
namespace FormalProof4FHE.HasteBoots.HayateRustDeferred

open HayateRustCalls HayateRustRun HayateRustFlow HayateRustChain HayateRustSource
open HayateRustDispatch (Configured tag selected foldId)
open HayateRustOpening (endpoint)
open HayateRustFold (gammaIndex)
open HayateRustOrdinary (leaf)
open HayateRustOrdinary (label)

set_option maxHeartbeats 3600000
set_option maxRecDepth 32000

variable {α S : Type} {m : Model α} {a f d : Call α} {r : Local α}
    {t : List (Event (Call α))} {b : Bool} {fx : Effects α S} {x y z : S}

abbrev observe := "helper::transcript::impl::is_classical"
abbrev transforms := "pcs::matrix_weighted::whir::deferred::transforms"

def ClassicalMode (fx : Effects α S) :=
  ∀ c x y, fx.leaf observe c x y → c.out = .flag true

def watch (b : Bool) := if b then 19 else 17
def gammaCall (b : Bool) := if b then 10 else 9
def gammaId (b : Bool) := if b then liftGamma.id else plainGamma.id
def branch (b : Bool) := if b then 12 else 11
def parameters (a : Call α) := ((a.arg 0).get 7).get 0
def path (ls : List Nat) : Plan := ls.map (fun i => ⟨[],[i]⟩)

def early (b : Bool) : List Nat :=
  if b then [24,1,2,3,4,5,6,7,8,10,12] else [24,1,2,3,4,5,8,9,11]

theorem dispatchReady (mode : Configured b (a.arg 0)) (kind : (a.arg 5).tag = tag b)
    (trace : Record library m dispatch.id a r t) :
    Follows (path (early b) ++ [⟨[],[watch b]⟩,⟨[22],[23]⟩]) t := by
  cases b
  · apply dispatch.plainOrder
    refine accepts_narrow (f := fun g => g.admits (eval m a r g.expr).tag) ?_ trace.control
    intro g _ h
    unfold dispatch.plainMode
    split
    next eq => simpa only [eq,eval,mode.nonhiding] using h
    next eq => simpa only [eq,eval,mode.scheme] using! h
    next eq => simpa only [eq,eval,mode.batchfold] using h
    next eq => simpa only [eq,eval,kind] using! h
    · rfl
  · apply dispatch.liftOrder
    refine accepts_narrow (f := fun g => g.admits (eval m a r g.expr).tag) ?_ trace.control
    intro g _ h
    unfold dispatch.liftMode
    split
    next eq => simpa only [eq,eval,mode.nonhiding] using h
    next eq => simpa only [eq,eval,mode.scheme] using! h
    next eq => simpa only [eq,eval,mode.batchfold] using h
    next eq => simpa only [eq,eval,kind] using! h
    · rfl

theorem dispatchDone (mode : Configured b (a.arg 0)) (kind : (a.arg 5).tag = tag b)
    (trace : Record library m dispatch.id a r t)
    (obs : (r (watch b)).tag = 1) :
    Follows (path (early b) ++ [⟨[],[watch b]⟩,⟨[],[22]⟩,⟨[],[23]⟩]) t := by
  cases b
  · apply dispatch.plainDoneOrder
    refine accepts_narrow (f := fun g => g.admits (eval m a r g.expr).tag) ?_ trace.control
    intro g _ h
    unfold dispatch.plainDoneMode
    split
    next eq => simpa only [eq,eval,mode.nonhiding] using h
    next eq => simpa only [eq,eval,mode.scheme] using! h
    next eq => simpa only [eq,eval,mode.batchfold] using h
    next eq => simpa only [eq,eval,kind] using! h
    next eq =>
      simp [watch] at obs
      simpa only [eq,eval,obs] using h
    · rfl
  · apply dispatch.liftDoneOrder
    refine accepts_narrow (f := fun g => g.admits (eval m a r g.expr).tag) ?_ trace.control
    intro g _ h
    unfold dispatch.liftDoneMode
    split
    next eq => simpa only [eq,eval,mode.nonhiding] using h
    next eq => simpa only [eq,eval,mode.scheme] using! h
    next eq => simpa only [eq,eval,mode.batchfold] using h
    next eq => simpa only [eq,eval,kind] using! h
    next eq =>
      simp [watch] at obs
      simpa only [eq,eval,obs] using h
    · rfl
theorem watch_true (mode : ClassicalMode fx)
    (call : Child library m fx dispatch.id a r t (watch b) x y) :
    (r (watch b)).tag = 1 := by
  obtain ⟨c,_,⟨eq,_⟩,step⟩ := call
  have ret : r (watch b) = c.out := by cases b <;> exact eq
  have yes : c.out = .flag true := by cases b <;> exact mode _ _ _ (leaf step)
  rw [ret,yes];rfl

def headPlan (b : Bool) : Plan :=
  path (if b then [24,1,2,3,4,5,6,7,8] else [24,1,2,3,4,5,8])

def head (m : Model α) (fx : Effects α S) (b : Bool) (a : Call α)
    (r : Local α) (t : List (Event (Call α))) :=
  Chain (Child library m fx dispatch.id a r t) (headPlan b)

structure Gamma (b : Bool) (a c : Call α) (r : Local α) : Prop where
  stages : c.arg 1 = a.arg 3
  output : c.out = r (gammaCall b)
  more : b = true → c.arg 2 = .flag ((a.arg 4).tag == 1) ∧ c.arg 3 = r 6 ∧ c.arg 4 = r 7

structure CallArgs (b : Bool) (a f : Call α) (r : Local α) : Prop where
  config : f.arg 0 = a.arg 0
  inner : f.arg 1 = parameters a
  commitments : f.arg 3 = (r 1).get 1
  stages : f.arg 4 = a.arg 3
  queries : f.arg (HayateRustBatchPath.canon b) = r 2
  layouts : b = true → f.arg 5 = r 6
  claims : f.arg (if b then 6 else 5) = r (if b then 7 else 4)
  gamma : f.arg (gammaIndex b) = r (gammaCall b)
  proof : f.arg (endpoint b) = (a.arg 5).get 0

theorem reader (call : Child library m fx dispatch.id a r t (gammaCall b) x y) :
    ∃ c, Gamma b a c r ∧ Run library m fx (.body (gammaId b)) c x y := by
  obtain ⟨c,_,⟨eq,_,args⟩,run⟩ := call
  have ret : r (gammaCall b) = c.out := by cases b <;> exact eq
  cases b
  · exact ⟨c,⟨args.1,ret.symm,by simp⟩,run⟩
  · exact ⟨c,⟨args.1,ret.symm,fun _ => ⟨args.2.1,args.2.2.1,args.2.2.2.1⟩⟩,run⟩

theorem invocation (call : Child library m fx dispatch.id a r t (branch b) x y) :
    ∃ f, CallArgs b a f r ∧ Run library m fx (.body (foldId b)) f x y := by
  obtain ⟨f,_,⟨_,_,args⟩,run⟩ := call
  cases b
  · exact ⟨f,⟨args.1,args.2.1,args.2.2.1,args.2.2.2.1,args.2.2.2.2.2.1,
      by simp,args.2.2.2.2.1,args.2.2.2.2.2.2.1,args.2.2.2.2.2.2.2.1⟩,run⟩
  · exact ⟨f,⟨args.1,args.2.1,args.2.2.1,args.2.2.2.1,args.2.2.2.2.2.2.1,
      fun _ => args.2.2.2.2.1,args.2.2.2.2.2.1,args.2.2.2.2.2.2.2.1,
      args.2.2.2.2.2.2.2.2.1⟩,run⟩

def donePlan (b : Bool) :=
  headPlan b ++ path [gammaCall b,branch b,watch b,22,23]

def Gives (m : Model α) (fx : Effects α S) (b : Bool) (a : Call α)
    (r : Local α) (t : List (Event (Call α))) (x y : S) :=
  ∃ u v z w e c f, head m fx b a r t x u ∧
    Gamma b a c r ∧ Run library m fx (.body (gammaId b)) c u v ∧
    CallArgs b a f r ∧ Run library m fx (.body (foldId b)) f v z ∧
    Child library m fx dispatch.id a r t (watch b) z w ∧
    Child library m fx dispatch.id a r t 22 w e ∧ Child library m fx dispatch.id a r t 23 e y

theorem dispatch_order (classical : ClassicalMode fx) (mode : Configured b (a.arg 0))
    (run : Run library m fx (.body dispatch.id) a x y) :
    (a.arg 5).tag = tag b ∧ ∃ r t, Record library m dispatch.id a r t ∧
      Gives m fx b a r t x y := by
  have kind := (selected mode run.returns).1
  obtain ⟨r,t,tr,seq⟩ := decompose run
  have rough := seq _ (dispatchReady mode kind tr)
  obtain ⟨_,_,end'⟩ := rough.split
  obtain ⟨_,call,_⟩ := end'.next
  have order : Follows (donePlan b) t := by
    have ok := dispatchDone mode kind tr (watch_true classical call)
    cases b <;> exact ok
  obtain ⟨u,pre,calls⟩ := (seq _ order).split
  obtain ⟨v,start,more⟩ := calls.next
  obtain ⟨z,op,more⟩ := more.next
  obtain ⟨w,test,more⟩ := more.next
  obtain ⟨e,finish,more⟩ := more.next
  obtain ⟨_,ret,h⟩ := more.next
  obtain ⟨c,cb,rc⟩ := reader start
  obtain ⟨f,fb,rf⟩ := invocation op
  rw [h.done] at ret
  exact ⟨kind,r,t,tr,u,v,z,w,e,c,f,pre,cb,rc,fb,rf,test,finish,ret⟩

theorem active {i : Nat} (trace : Record library m i a r t) :
    Accepts (library i).code t :=
  accepts_widen (g := (library i).active m a r) (fun _ h => (List.mem_filter.mp h).1) trace.control

def claimName := "HasteBoots deferred multi-stage WHIR claims v1"
def childName := "classical deferred multi-stage WHIR child v1"
def childContext := "deferred multi-stage WHIR PCS"
def transformName := "WHIR deferred stage virtual NTT v1"
def layoutsName := "LiftWHIR deferred row layouts v1"
def evalsName := "LiftWHIR deferred row evals v1"
def gammaName := "WHIR deferred batch gamma v1"

def announce (a : Call α) : Value α :=
  .fields [a.arg 6,a.arg 2,a.arg 3,a.arg 4,a.arg 5]

def Begin (fx : Effects α S) (a : Call α) (x y : S) :=
  ∃ u v w post test fork ret,
    fx.leaf "helper::transcript::impl::append_message" post x u ∧
    post.arg 1 = label claimName ∧ post.arg 2 = announce a ∧
    fx.leaf observe test u v ∧
    fx.leaf "helper::transcript::impl::fork_classical_extension" fork v w ∧
    fork.arg 1 = label childName ∧ fork.arg 2 = label childContext ∧
    fx.leaf "mir::return" ret w y

theorem beginning (classical : ClassicalMode fx)
    (run : Run library m fx (.body beginDeferred.id) a x y) : Begin fx a x y := by
  obtain ⟨r,t,trace,next⟩ := decompose run
  obtain ⟨_,_,more⟩ := (next _ (beginDeferred.order
    (active trace))).next
  obtain ⟨_,⟨c,_,⟨eq,_⟩,step⟩,_⟩ := more.next
  have active : (r 2).tag = 1 := by
    have comes : r 2 = c.out := eq
    rw [comes,classical _ _ _ (leaf step)];rfl
  have order : Follows beginDeferred.classicalPlan t := by
    apply beginDeferred.classicalOrder
    refine accepts_narrow (f := fun g => g.admits (eval m a r g.expr).tag) ?_ trace.control
    intro g _ h
    unfold beginDeferred.classicalMode
    split
    next eq => simpa only [eq,eval,active] using h
    · rfl
  obtain ⟨u,⟨post,_,⟨_,_,args⟩,op⟩,rest⟩ := (next _ order).next
  obtain ⟨v,⟨test,_,_,check⟩,rest⟩ := rest.next
  obtain ⟨w,⟨fork,_,⟨_,_,fork'⟩,ff⟩,rest⟩ := rest.next
  obtain ⟨_,⟨ret,_,_,exit⟩,done⟩ := rest.next
  rw [← done.done]
  exact ⟨u,v,w,post,test,fork,ret,leaf op,args.1,args.2.1,leaf check,leaf ff,
    fork'.1,fork'.2.1,leaf exit⟩

def tslot (b : Bool) := if b then 5 else 3

def note (b : Bool) (a : Call α) := b && decide ((a.arg 2).tag = 1)

def info (b layouts ntt : Bool) :=
  if b then (if layouts then [1] else []) ++ [5] ++ (if ntt then [2] else []) ++ [3]
  else [3] ++ if ntt then [1] else []

def drawPlan (b layouts ntt : Bool) :=
  path (info b layouts ntt) ++ path (if b then [4,6] else [2,4])

theorem draw_order (b layouts ntt : Bool)
    (trace : Record library m (gammaId b) a r t)
    (has : b = true → (a.arg 2).tag = layouts.toNat)
    (blocks : (r (tslot b)).tag = ntt.toNat) :
    Follows (drawPlan b layouts ntt) t := by
  cases b
  · cases ntt
    · apply plainGamma.mode0Order
      refine accepts_narrow (f := fun g => g.admits (eval m a r g.expr).tag) ?_ trace.control
      intro g _ h
      unfold plainGamma.mode0Mode
      split
      next eq =>
        change (r 3).tag = 0 at blocks
        simpa only [eq,eval,blocks] using h
      · rfl
    · apply plainGamma.mode1Order
      refine accepts_narrow (f := fun g => g.admits (eval m a r g.expr).tag) ?_ trace.control
      intro g _ h
      unfold plainGamma.mode1Mode
      split
      next eq =>
        change (r 3).tag = 1 at blocks
        simpa only [eq,eval,blocks] using h
      · rfl
  · have active := has rfl
    cases layouts <;> cases ntt
    · apply liftGamma.mode0Order
      refine accepts_narrow (f := fun g => g.admits (eval m a r g.expr).tag) ?_ trace.control
      intro g _ h
      unfold liftGamma.mode0Mode
      split
      next eq => simpa only [eq,eval,active] using! h
      next eq =>
        change (r 5).tag = 0 at blocks
        simpa only [eq,eval,blocks] using h
      · rfl
    · apply liftGamma.mode1Order
      refine accepts_narrow (f := fun g => g.admits (eval m a r g.expr).tag) ?_ trace.control
      intro g _ h
      unfold liftGamma.mode1Mode
      split
      next eq => simpa only [eq,eval,active] using! h
      next eq =>
        change (r 5).tag = 1 at blocks
        simpa only [eq,eval,blocks] using h
      · rfl
    · apply liftGamma.mode2Order
      refine accepts_narrow (f := fun g => g.admits (eval m a r g.expr).tag) ?_ trace.control
      intro g _ h
      unfold liftGamma.mode2Mode
      split
      next eq => simpa only [eq,eval,active] using! h
      next eq =>
        change (r 5).tag = 0 at blocks
        simpa only [eq,eval,blocks] using h
      · rfl
    · apply liftGamma.mode3Order
      refine accepts_narrow (f := fun g => g.admits (eval m a r g.expr).tag) ?_ trace.control
      intro g _ h
      unfold liftGamma.mode3Mode
      split
      next eq => simpa only [eq,eval,active] using! h
      next eq =>
        change (r 5).tag = 1 at blocks
        simpa only [eq,eval,blocks] using h
      · rfl
end FormalProof4FHE.HasteBoots.HayateRustDeferred
