module
public import FormalProof4FHE.HasteBoots.HayateRustDeferred
public import FormalProof4FHE.HasteBoots.HayateRustChecks

@[expose] public section
/-!
# The unmasked Mult-GKR verifier

The length tests, integer predicate and return value of each call are
read from the same accepting frame. In particular the initial point
passed to the layer verifier is the one sampled for this proof.
-/
namespace FormalProof4FHE.HasteBoots.HayateRustGkr

open HayateRustCalls HayateRustRun HayateRustFlow HayateRustChain HayateRustSource
open HayateRustChecks (lookupId)
open HayateRustDeferred (path)
open HayateRustOrdinary (testResult)

set_option maxHeartbeats 2800000
set_option maxRecDepth 26000

variable {α S : Type} {m : Model α} {a c : Call α} {r : Local α}
    {t : List (Event (Call α))} {batch linear : Bool} {fx : Effects α S} {x y z : S}

abbrev canonical := "snarks::packed_extension_lookup::canonical::mult_gkr::canonical_requests"
abbrev totals := "snarks::packed_extension_lookup::canonical::mult_gkr::verifier::correct_totals"

abbrev pull := "snarks::packed_extension::scalar_query"
abbrev projectRows := "snarks::packed_extension_lookup::canonical::mult_gkr::verifier::project_terminal"
abbrev conclude := "snarks::packed_extension_lookup::canonical::mult_gkr::verifier::terminal"
abbrev prepare := "snarks::packed_extension_lookup::canonical::mult_gkr::selected_claims"
abbrev usage := "snarks::packed_extension_lookup::canonical::mult_gkr::used_slots"

def result (a : Call α) (r : Local α) := if (a.arg 6).tag = 1 then r 9 else r 10

def preflight (batch : Bool) := if batch then stackedPreflight.id else directPreflight.id
def checked (batch : Bool) := if batch then stackedUsed.id else directUsed.id

def prior (linear : Bool) := path (if linear then [1,19,2] else [1,2])

def phase := path [20,3,4,5,6,10]

def postlude : Plan := ⟨[11],[12]⟩ :: path [13,14,15,16,17,18,21]

def order (linear : Bool) := prior linear ++ (phase ++ postlude)

structure Shape (a : Call α) (r : Local α) : Prop where
  width : ((a.arg 5).get 1).len = ((r 2).get 2).num
  depth : ((a.arg 5).get 2).len = ((r 2).get 0).num - 1
  rows : ((a.arg 5).get 3).len = (a.arg 2).len
  sums : (r 3).tag = 1
  terminal : (r 14).tag = 1

private theorem same {x y : Nat}
    (ok : ([1].contains (x != y).toNat == false) = true) : x = y := by
  apply Classical.byContradiction
  intro ne
  rw [bne_iff_ne.mpr ne] at ok
  contradiction

private theorem one {x : Nat} (ok : ([1].contains x == true) = true) : x = 1 := by
  simpa using ok

theorem dimensions (h : Record library m (lookupId batch) a r t) : Shape a r := by
  cases batch
  · have u := algebra.tests (f := testResult m a r) h.control
    exact ⟨same (u 5 (by decide +kernel) _ rfl),same (u 7 (by decide +kernel) _ rfl),
      same (u 9 (by decide +kernel) _ rfl),one (u 10 (by decide +kernel) _ rfl),
      one (u 14 (by decide +kernel) _ rfl)⟩
  · have u := stackedAlgebra.tests (f := testResult m a r) h.control
    exact ⟨same (u 5 (by decide +kernel) _ rfl),same (u 7 (by decide +kernel) _ rfl),
      same (u 9 (by decide +kernel) _ rfl),one (u 10 (by decide +kernel) _ rfl),
      one (u 14 (by decide +kernel) _ rfl)⟩

theorem ordered (mode : (a.arg 6).tag = 0)
    (size : (a.arg 4).len = if linear then 18 else 0)
    (h : Record library m (lookupId batch) a r t) :
    Follows (order linear) t := by
  cases batch <;> cases linear
  · apply algebra.directOrder
    refine accepts_narrow (f := testResult m a r) ?_ h.control
    intro g _ ok
    unfold algebra.directMode
    split
    next eq => simpa only [testResult,eq,eval,mode] using ok
    next eq => simpa only [testResult,eq,eval,Value.tag,size] using! ok
    · rfl
  · apply algebra.linearOrder
    refine accepts_narrow (f := testResult m a r) ?_ h.control
    intro g _ ok
    unfold algebra.linearMode
    split
    next eq => simpa only [testResult,eq,eval,mode] using ok
    next eq => simpa only [testResult,eq,eval,Value.tag,size] using! ok
    · rfl
  · apply stackedAlgebra.directOrder
    refine accepts_narrow (f := testResult m a r) ?_ h.control
    intro g _ ok
    unfold stackedAlgebra.directMode
    split
    next eq => simpa only [testResult,eq,eval,mode] using ok
    next eq => simpa only [testResult,eq,eval,Value.tag,size] using! ok
    · rfl
  · apply stackedAlgebra.linearOrder
    refine accepts_narrow (f := testResult m a r) ?_ h.control
    intro g _ ok
    unfold stackedAlgebra.linearMode
    split
    next eq => simpa only [testResult,eq,eval,mode] using ok
    next eq => simpa only [testResult,eq,eval,Value.tag,size] using! ok
    · rfl

abbrev At (m : Model α) (fx : Effects α S) (batch : Bool) (a : Call α)
    (r : Local α) (t : List (Event (Call α))) :=
  Child library m fx (lookupId batch) a r t

theorem sequence (mode : (a.arg 6).tag = 0)
    (size : (a.arg 4).len = if linear then 18 else 0)
    (run : Run library m fx (.body (lookupId batch)) a x y) :
    ∃ r t u v, Shape a r ∧ Chain (At m fx batch a r t) (prior linear) x u ∧
      Chain (At m fx batch a r t) phase u v ∧ Chain (At m fx batch a r t) postlude v y := by
  obtain ⟨r,t,h,seq⟩ := decompose run
  obtain ⟨u,intro',next⟩ := (seq _ (ordered mode size h)).split
  obtain ⟨v,work,finish⟩ := next.split
  exact ⟨r,t,u,v,dimensions h,intro',work,finish⟩
theorem canonical_call (h : At m fx batch a r t 1 x y) :
    ∃ c, c.arg 0 = a.arg 3 ∧
      r 1 = c.out ∧
      Run library m fx (.foreign canonical) c x y := by
  obtain ⟨c,_,⟨out,_,args⟩,run⟩ := h
  cases batch <;> exact ⟨c,args.1,out,run⟩

theorem preflight_call (h : At m fx batch a r t 2 x y) :
    ∃ c, c.arg 1 = a.arg 1 ∧
      c.arg 2 = a.arg 2 ∧
      c.arg 3 = r 1 ∧
      r 2 = c.out ∧
      Run library m fx (.body (preflight batch)) c x y := by
  obtain ⟨c,_,⟨out,_,args⟩,run⟩ := h
  cases batch <;> exact ⟨c,args.1,args.2.1,args.2.2.1,out,run⟩

theorem sums_call (h : At m fx batch a r t 3 x y) :
    ∃ c, c.arg 0 = r 1 ∧
      c.arg 1 = (a.arg 5).get 0 ∧
      c.arg 2 = .word (wrappingShift 1 ((r 2).get 0).num) ∧
      r 3 = c.out ∧
      Run library m fx (.foreign totals) c x y := by
  obtain ⟨c,_,⟨out,_,args⟩,run⟩ := h
  cases batch <;> exact ⟨c,args.1,args.2.1,args.2.2.1,out,run⟩

theorem child_call (h : At m fx batch a r t 4 x y) :
    ∃ c, c.arg 1 = (a.arg 5).get 0 ∧
      r 4 = c.out ∧
      Run library m fx (.body multChild.id) c x y := by
  obtain ⟨c,_,⟨out,_,args⟩,run⟩ := h
  cases batch <;> exact ⟨c,args.1,out,run⟩

theorem top_call (h : At m fx batch a r t 5 x y) :
    ∃ c, c.arg 1 = r 1 ∧
      c.arg 2 = (a.arg 5).get 0 ∧
      c.arg 3 = (a.arg 5).get 1 ∧
      r 5 = c.out ∧
      Run library m fx (.body topProducts.id) c x y := by
  obtain ⟨c,_,⟨out,_,args⟩,run⟩ := h
  cases batch <;> exact ⟨c,args.1,args.2.1,args.2.2.1,out,run⟩

theorem first_call (h : At m fx batch a r t 6 x y) :
    ∃ c, c.arg 1 = (a.arg 5).get 1 ∧
      r 6 = c.out ∧
      Run library m fx (.body startProducts.id) c x y := by
  obtain ⟨c,_,⟨out,_,args⟩,run⟩ := h
  cases batch <;> exact ⟨c,args.1,out,run⟩

theorem layers_call (h : At m fx batch a r t 10 x y) :
    ∃ c, c.arg 1 = (a.arg 5).get 2 ∧
      c.arg 2 = r 6 ∧
      c.arg 3 = .variant 0 [] ∧
      r 10 = c.out ∧
      Run library m fx (.body productLayers.id) c x y := by
  obtain ⟨c,_,⟨out,_,args⟩,run⟩ := h
  cases batch <;> exact ⟨c,args.1,args.2.1,args.2.2.1,out,run⟩

theorem used_call (h : At m fx batch a r t 20 x y) :
    ∃ c, c.arg 0 = .word (a.arg 2).len ∧
      c.arg 1 = r 1 ∧
      c.arg 2 = a.arg 4 ∧
      r 20 = c.out ∧
      Run library m fx (.foreign usage) c x y := by
  obtain ⟨c,_,⟨out,_,args⟩,run⟩ := h
  cases batch <;> exact ⟨c,args.1,args.2.1,args.2.2.1,out,run⟩

theorem query_call (h : At m fx batch a r t 12 x y) :
    ∃ c, c.arg 1 = (r 2).get 1 ∧
      c.arg 2 = (result a r).get 1 ∧
      r 12 = c.out ∧
      Run library m fx (.foreign pull) c x y := by
  obtain ⟨c,_,⟨out,_,args⟩,run⟩ := h
  cases batch <;> exact ⟨c,args.1,args.2.1,out,run⟩

theorem submit_call (h : At m fx batch a r t 13 x y) :
    ∃ c, c.arg 0 = r 12 ∧
      c.arg 1 = (r 2).get 1 ∧
      c.arg 2 = (a.arg 5).get 3 ∧
      r 13 = c.out ∧
      Run library m fx (.foreign projectRows) c x y := by
  obtain ⟨c,_,⟨out,_,args⟩,run⟩ := h
  cases batch <;> exact ⟨c,args.1,args.2.1,args.2.2.1,out,run⟩

theorem terminal_call (h : At m fx batch a r t 14 x y) :
    ∃ c, c.arg 0 = r 1 ∧
      c.arg 1 = a.arg 4 ∧
      c.arg 2 = r 5 ∧
      c.arg 3 = (result a r).get 2 ∧
      c.arg 4 = r 13 ∧
      r 14 = c.out ∧
      Run library m fx (.foreign conclude) c x y := by
  obtain ⟨c,_,⟨out,_,args⟩,run⟩ := h
  cases batch <;> exact ⟨c,args.1,args.2.1,args.2.2.1,args.2.2.2.1,args.2.2.2.2.1,out,run⟩

theorem post_call (h : At m fx batch a r t 15 x y) :
    ∃ c, c.arg 1 = (HayateRustOrdinary.label "Mult-GKR terminal sources v1") ∧
      c.arg 2 = (a.arg 5).get 3 ∧
      Run library m fx (.foreign HayateRustChecks.appendMessage) c x y := by
  obtain ⟨c,_,⟨_,_,args⟩,run⟩ := h
  cases batch <;> exact ⟨c,args.1,args.2.1,run⟩

theorem link_call (h : At m fx batch a r t 16 x y) :
    ∃ c, r 16 = c.out ∧
      Run library m fx (.body lookupFinish.id) c x y := by
  obtain ⟨c,_,⟨out,_,_⟩,run⟩ := h
  cases batch <;> exact ⟨c,out,run⟩

theorem linear_call (h : At m fx batch a r t 19 x y) :
    ∃ c, c.arg 1 = (HayateRustOrdinary.label "canonical mult-gkr virtual linear v1") ∧
      c.arg 2 = a.arg 4 ∧
      Run library m fx (.foreign HayateRustChecks.appendMessage) c x y := by
  obtain ⟨c,_,⟨_,_,args⟩,run⟩ := h
  cases batch <;> exact ⟨c,args.1,args.2.1,run⟩

theorem sources_call (h : At m fx batch a r t 17 x y) :
    ∃ c, c.arg 0 = a.arg 2 ∧
      c.arg 1 = r 20 ∧
      c.arg 2 = (a.arg 5).get 3 ∧
      r 17 = c.out ∧
      Run library m fx (.body (checked batch)) c x y := by
  obtain ⟨c,_,⟨out,_,args⟩,run⟩ := h
  cases batch <;> exact ⟨c,args.1,args.2.1,args.2.2.1,out,run⟩

theorem claims_call (h : At m fx batch a r t 18 x y) :
    ∃ c, c.arg 1 = r 17 ∧
      c.arg 2 = (r 12).get 0 ∧
      c.arg 3 = (a.arg 5).get 3 ∧
      r 18 = c.out ∧
      Run library m fx (.foreign prepare) c x y := by
  obtain ⟨c,_,⟨out,_,args⟩,run⟩ := h
  cases batch <;> exact ⟨c,args.1,args.2.1,args.2.2.1,out,run⟩

theorem return_call (h : At m fx batch a r t 21 x y) :
    a.out = .fields [(result a r).get 0,(result a r).get 1,r 18] ∧
    ∃ c, Run library m fx (.foreign "mir::return") c x y := by
  obtain ⟨c,_,⟨_,_,args⟩,run⟩ := h
  cases batch <;> exact ⟨args.1,c,run⟩
theorem project {fx' : Effects α S} {lib : Library} {target : Target}
    (body : ∀ f c x y es, fx.region f c x y es → fx'.region f c x y es)
    (external : ∀ n c x y, fx.leaf n c x y → fx'.leaf n c x y)
    (run : Run lib m fx target a x y) : Run lib m fx' target a x y := by
  induction run with
  | foreign result h => exact .foreign result (external _ _ _ _ h)
  | frame r es result scope path steps args _ ih =>
    exact .frame r es result (body _ _ _ _ _ scope) path steps args ih
open HayateRustDeferred (active observe ClassicalMode)
open HayateRustOrdinary (label leaf Post)

def multiplicities := "canonical mult-gkr multiplicities v1"
def expanded := "extension lookup multiplicities"
def childName := "classical extension lookup child v1"
def childContext := "packed extension tuple lookup"
def requests := "canonical mult-gkr extension lookups v1"
def backend := "packed canonical backend extension tuple lookup v1"
def linearName := "canonical mult-gkr virtual linear v1"
def sourceName := "Mult-GKR terminal sources v1"

abbrev Forking (fx : Effects α S) (x y : S) :=
  ∃ fork, fx.leaf "helper::transcript::impl::fork_classical_extension" fork x y ∧
    fork.arg 1 = label childName ∧ fork.arg 2 = label childContext

def Opening (fx : Effects α S) (a : Call α) (x y : S) :=
  ∃ u v w test ret, Post fx expanded (a.arg 1) x u ∧ fx.leaf observe test u v ∧
    Forking fx v w ∧ fx.leaf "mir::return" ret w y

theorem opened (classical : ClassicalMode fx)
    (run : Run library m fx (.body lookupChild.id) a x y) : Opening fx a x y := by
  obtain ⟨r,t,trace,next⟩ := decompose run
  obtain ⟨_,_,more⟩ := (next _ (lookupChild.order
    (active trace))).next
  obtain ⟨_,⟨c,_,⟨eq,_⟩,step⟩,_⟩ := more.next
  have active : (r 2).tag = 1 := by
    have comes : r 2 = c.out := eq
    rw [comes,classical _ _ _ (leaf step)];rfl
  have order : Follows lookupChild.classicalPlan t := by
    apply lookupChild.classicalOrder
    refine accepts_narrow (f := fun g => g.admits (eval m a r g.expr).tag) ?_ trace.control
    intro g _ h
    unfold lookupChild.classicalMode
    split
    next eq => simpa only [eq,eval,active] using h
    · rfl
  obtain ⟨u,⟨post,_,⟨_,_,args⟩,op⟩,rest⟩ := (next _ order).next
  obtain ⟨v,⟨test,_,_,check⟩,rest⟩ := rest.next
  obtain ⟨w,⟨fork,_,⟨_,_,fork'⟩,ff⟩,rest⟩ := rest.next
  obtain ⟨_,⟨ret,_,_,exit⟩,done⟩ := rest.next
  rw [← done.done]
  exact ⟨u,v,w,test,ret,⟨post,args.1,args.2.1,leaf op⟩,leaf check,
    ⟨fork,leaf ff,fork'.1,fork'.2.1⟩,leaf exit⟩

def Start (fx : Effects α S) (a : Call α) (x y : S) :=
  ∃ u v c ret, Post fx multiplicities (a.arg 1) x u ∧ Opening fx c u v ∧
    fx.leaf "mir::return" ret v y

theorem initial (classical : ClassicalMode fx)
    (run : Run library m fx (.body multChild.id) a x y) : Start fx a x y := by
  obtain ⟨_,_,trace,next⟩ := decompose run
  obtain ⟨u,⟨post,_,⟨_,_,args⟩,op⟩,rest⟩ := (next _ (multChild.order (active trace))).next
  obtain ⟨v,⟨c,_,_,call⟩,rest⟩ := rest.next
  obtain ⟨_,⟨ret,_,_,exit⟩,done⟩ := rest.next
  rw [← done.done]
  exact ⟨u,v,c,ret,⟨post,args.1,args.2.1,leaf op⟩,opened classical call,leaf exit⟩

def Ending (fx : Effects α S) (x y : S) :=
  ∃ u v test link ret, fx.leaf observe test x u ∧
    fx.leaf "helper::transcript::impl::finish_classical_child" link u v ∧
    fx.leaf "mir::return" ret v y

theorem ended (classical : ClassicalMode fx)
    (run : Run library m fx (.body lookupFinish.id) a x y) : Ending fx x y := by
  obtain ⟨r,t,trace,next⟩ := decompose run
  obtain ⟨_,⟨c,_,⟨eq,_⟩,step⟩,_⟩ := (next _ (lookupFinish.order (active trace))).next
  have active : (r 1).tag = 1 := by
    have comes : r 1 = c.out := eq
    rw [comes,classical _ _ _ (leaf step)];rfl
  have order : Follows lookupFinish.classicalPlan t := by
    apply lookupFinish.classicalOrder
    refine accepts_narrow (f := fun g => g.admits (eval m a r g.expr).tag) ?_ trace.control
    intro g _ h
    unfold lookupFinish.classicalMode
    split
    next eq => simpa only [eq,eval,active] using h
    · rfl
  obtain ⟨u,⟨test,_,_,check⟩,rest⟩ := (next _ order).next
  obtain ⟨v,⟨link,_,_,op⟩,rest⟩ := rest.next
  obtain ⟨_,⟨ret,_,_,exit⟩,done⟩ := rest.next
  rw [← done.done]
  exact ⟨u,v,test,link,ret,leaf check,leaf op,leaf exit⟩
def issue (batch : Bool) := if batch then stackedIssue.id else directIssue.id
def binder (batch : Bool) := if batch then stackedBind.id else directBind.id

def submit (m : Model α) (fx : Effects α S) (batch : Bool) (a : Call α) (x y : S) :=
  ∃ u v, ∃ c ret : Call α, Post fx requests (a.arg 3) x u ∧
    c.arg 1 = a.arg 1 ∧ c.arg 2 = a.arg 2 ∧ c.arg 3 = a.arg 3 ∧
    a.out = c.out ∧ Run library m fx (.body (issue batch)) c u v ∧
    fx.leaf "mir::return" ret v y

theorem preflight_path (run : Run library m fx (.body (preflight batch)) a x y) :
    submit m fx batch a x y := by
  obtain ⟨r,t,h,seq⟩ := decompose run
  have order : Follows (path [1,2,3]) t := by
    cases batch
    · exact directPreflight.order (active h)
    · exact stackedPreflight.order (active h)
  obtain ⟨u,⟨post,_,⟨_,_,args⟩,op⟩,rest⟩ := (seq _ order).next
  obtain ⟨v,⟨c,_,⟨eq,_,vs⟩,call⟩,rest⟩ := rest.next
  obtain ⟨_,⟨ret,_,⟨_,_,out⟩,exit⟩,done⟩ := rest.next
  have pre : Post fx requests (a.arg 3) x u := by
    cases batch <;> exact ⟨post,args.1,args.2.1,leaf op⟩
  have returned : a.out = r 2 := by cases batch <;> exact out.1
  have val : r 2 = c.out := by cases batch <;> exact eq
  rw [← done.done]
  cases batch <;> exact ⟨u,v,c,ret,pre,vs.1,vs.2.1,vs.2.2.1,returned.trans val,call,leaf exit⟩

def variables (batch : Bool) (params : Value α) :=
  (params.get (if batch then 1 else 0)).num

def columns (batch : Bool) (params : Value α) :=
  (params.get (if batch then 2 else 1)).num

def dimensionsOf (batch : Bool) (params : Value α) : Value α :=
  .fields [.word ((variables batch params + (columns batch params).log2) % 2^64),
    params.get (if batch then 2 else 1)]

def tuple (m : Model α) (a : Call α) (src helper : Value α) : Value α :=
  .fields [a.arg 1,m.named "algebra::extension::binomial_extension::impl::D#1",helper,src]

def families (batch : Bool) := ((library (binder batch)).sites 1).target
def context (batch : Bool) := ((library (binder batch)).sites 2).target

def Contextual (m : Model α) (fx : Effects α S) (batch : Bool) (a : Call α) (x y : S) :=
  ∃ u v w, ∃ cs helper ret : Call α,
    cs.arg 0 = a.arg 3 ∧ Run library m fx (families batch) cs x u ∧
    helper.arg 0 = a.arg 2 ∧ Run library m fx (context batch) helper u v ∧
    Post fx backend (tuple m a cs.out helper.out) v w ∧ fx.leaf "mir::return" ret w y

theorem explicit (run : Run library m fx (.body (binder batch)) a x y) :
    a.out = dimensionsOf batch (((a.arg 3).get 0).get 0) ∧ Contextual m fx batch a x y := by
  obtain ⟨r,t,h,seq⟩ := decompose run
  have ord : Follows (path [1,2,3,4]) t := by
    cases batch
    · exact directBind.order (active h)
    · exact stackedBind.order (active h)
  obtain ⟨u,⟨cs,_,⟨one,_,arg⟩,get⟩,rest⟩ := (seq _ ord).next
  obtain ⟨v,⟨helper,_,⟨two,_,vs⟩,ctx⟩,rest⟩ := rest.next
  obtain ⟨w,⟨post,_,⟨_,_,args⟩,op⟩,rest⟩ := rest.next
  obtain ⟨_,⟨ret,_,⟨_,_,out⟩,exit⟩,done⟩ := rest.next
  have pre : Post fx backend (tuple m a (r 1) (r 2)) v w := by
    cases batch <;> exact ⟨post,args.1,args.2.1,leaf op⟩
  have pair : r 1 = cs.out ∧ r 2 = helper.out := by cases batch <;> exact ⟨one,two⟩
  rw [pair.1,pair.2] at pre
  rw [← done.done]
  cases batch <;> exact ⟨out.1,u,v,w,cs,helper,ret,arg.1,get,vs.1,ctx,pre,leaf exit⟩
end FormalProof4FHE.HasteBoots.HayateRustGkr
