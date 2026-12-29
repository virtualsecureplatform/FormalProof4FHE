module
public import FormalProof4FHE.HasteBoots.HayateRustGkr

@[expose] public section
/-!
# From radix checks to the shared lookup and back

Follow the requests and commitment references through the two direct
and two batched verifiers. In a batch, the point returned by the same
lookup supplies both the scalar query and the gate coordinates.
-/

namespace FormalProof4FHE.HasteBoots.HayateRustVirtual

open HayateRustCalls HayateRustRun HayateRustFlow HayateRustChain HayateRustSource
open HayateRustChecks (lookupId batchId directId batchProof digits special borrowCount appendMessage)
open HayateRustDeferred (active path)
open HayateRustOrdinary (testResult leaf Post)
open HayateRustGkr (pull)

set_option maxHeartbeats 3200000
set_option maxRecDepth 26000

variable {α S : Type} {m : Model α} {a : Call α} {r : Local α}
  {t : List (Event (Call α))} {b : Bool} {fx : Effects α S} {x y : S}

abbrev construct := "snarks::packed_decomposition::canonical::gkr::registry::virtual_requests"
abbrev concat := "snarks::packed_decomposition::canonical::gkr::registry::ordered_sources"
abbrev splitPoint := "snarks::packed_decomposition::canonical::gkr::projection::split_point"
abbrev verify := "snarks::packed_decomposition::canonical::gkr::projection::matches"
abbrev configure := "snarks::packed_decomposition::impl::new"
abbrev repeated := "snarks::packed_extension_lookup::canonical::mult_gkr::stacked_oracles"
abbrev ret := "mir::return"

def gates (b : Bool) (a : Call α) := a.arg (if b then 4 else 3)
def proof (b : Bool) (a : Call α) := a.arg (batchProof b)
def rounded (n : Nat) := if n ≤ 1 then 1 else 2^((n - 1).log2+1) % 2^64
def exponent (b : Bool) (a : Call α) := (rounded (gates b a).num).log2

def variables (p : Value α) := (p.get 0).num
def width (p : Value α) := (p.get 1).num
def scalar (p : Value α) := (variables p + (width p).log2) % 2^64
def size (b : Bool) (a : Call α) :=
  ((if b then rounded (gates b a).num else (gates b a).num) *
    wrappingShift 1 (scalar (a.arg 2))) % 2^64
def cut (b : Bool) (a : Call α) := if b then (a.arg 3).num.log2 else scalar (a.arg 2)
def slots (b : Bool) (r : Local α) :=
  let n := (r 10).num
  let limbs := if b then (2*n)%2^64 else n
  let extra := if (r 4).tag = 1 then (if b then 2 else 1) else
    if b then (2*(n-1))%2^64 else n-1
  (limbs + extra) % 2^64

def batchLead := path [10,4,1,5,6]
def batchTail := path [7,8,9,3,11]
abbrev Batch (m : Model α) (fx : Effects α S) (b : Bool) (a : Call α)
    (r : Local α) (t : List (Event (Call α))) := Child library m fx (batchId b) a r t
abbrev Direct (m : Model α) (fx : Effects α S) (b : Bool) (a : Call α)
    (r : Local α) (t : List (Event (Call α))) := Child library m fx (directId b) a r t

structure Tests (b : Bool) (a : Call α) (r : Local α) : Prop where
  borrows : ((proof b a).get 0).len = (gates b a).num
  evals : ((proof b a).get 2).len = (gates b a).num
  verified : (r 9).tag = 1

private theorem same {x y : Nat}
    (ok : ([1].contains (x != y).toNat == false) = true) : x = y := by
  apply Classical.byContradiction
  intro ne
  rw [bne_iff_ne.mpr ne] at ok
  contradiction

private theorem one {x : Nat} (ok : ([1].contains x == true) = true) : x = 1 := by
  simpa using ok

theorem batched (h : Run library m fx (.body (batchId b)) a x y) :
    ∃ r t, Tests b a r ∧ Chain (Batch m fx b a r t) (batchLead ++ path [2] ++ batchTail) x y := by
  obtain ⟨r,t,rec',seq⟩ := decompose h
  refine ⟨r,t,?_,seq _ ?_⟩
  · cases b
    · have u := batchSingle.tests (f := testResult m a r) rec'.control
      exact ⟨same (u 3 (by decide +kernel) _ rfl),same (u 5 (by decide +kernel) _ rfl),
        one (u 8 (by decide +kernel) _ rfl)⟩
    · have u := batchPair.tests (f := testResult m a r) rec'.control
      exact ⟨same (u 3 (by decide +kernel) _ rfl),same (u 5 (by decide +kernel) _ rfl),
        one (u 10 (by decide +kernel) _ rfl)⟩
  · cases b
    · exact batchSingle.order (active rec')
    · exact batchPair.order (active rec')

def boundInputs (b : Bool) : Plan :=
  if b then [⟨[1],[2]⟩] else path [1,2]
def directLead := path [3,4,5,7,8]
def directTail := path [6,9]

theorem direct (h : Run library m fx (.body (directId b)) a x y) :
    ∃ r t, Chain (Direct m fx b a r t) (boundInputs b ++ (directLead ++ directTail)) x y := by
  obtain ⟨r,t,rec',seq⟩ := decompose h
  refine ⟨r,t,seq _ ?_⟩
  cases b
  · exact single.order (active rec')
  · exact pair.order (active rec')
def singles (b : Bool) :=
  if b then "packed canonical virtual decomposition pair interior borrow roots v16"
  else "packed canonical virtual decomposition single interior borrow roots v16"
def roots (b : Bool) :=
  if b then "HasteBoots fused K-gate Role-0 virtual decomposition v17-ro"
  else "HasteBoots fused K-gate Role-2 virtual decomposition v16"
def values (b : Bool) :=
  if b then "HasteBoots fused Role-0 GKR per-gate evals v17-ro"
  else "HasteBoots fused Role-2 GKR per-gate evals v16"

def packed (b : Bool) (a : Call α) : Value α :=
  if b then .fields [gates b a,a.arg 3,(proof b a).get 0]
  else .fields [gates b a,(proof b a).get 0]

def initial (b : Bool) (a : Call α) := if b then (a.arg 4).get 0 else a.arg 4
def other (b : Bool) (a : Call α) := if b then (a.arg 4).get 1 else Value.fields []

def depth (b : Bool) (a : Call α) : Value α :=
  .word ((variables (a.arg 2) + exponent b a) % 2^64)

theorem Batch.decimals (h : Batch m fx b a r t 10 x y) :
    ∃ c, c.arg 0 = a.arg 1 ∧
      r 10 = c.out ∧
      Run library m fx (.foreign digits) c x y := by
  obtain ⟨c,_,⟨out,_,args⟩,run⟩ := h
  cases b <;> exact ⟨c,args.1,out,run⟩

theorem Batch.radix (h : Batch m fx b a r t 4 x y) :
    ∃ c, c.arg 0 = a.arg 1 ∧
      r 4 = c.out ∧
      Run library m fx (.foreign special) c x y := by
  obtain ⟨c,_,⟨out,_,args⟩,run⟩ := h
  cases b <;> exact ⟨c,args.1,out,run⟩

theorem Batch.posted (h : Batch m fx b a r t 1 x y) :
    ∃ c, c.arg 1 = HayateRustOrdinary.label (roots b) ∧
      c.arg 2 = packed b a ∧
      r 1 = c.out ∧
      Run library m fx (.foreign appendMessage) c x y := by
  obtain ⟨c,_,⟨out,_,args⟩,run⟩ := h
  cases b <;> exact ⟨c,args.1,args.2.1,out,run⟩

theorem Batch.enlarged (h : Batch m fx b a r t 5 x y) :
    ∃ c, c.arg 0 = (a.arg 1).get 0 ∧
      c.arg 1 = .word (size b a) ∧
      c.arg 2 = (a.arg 1).get 2 ∧
      r 5 = c.out ∧
      Run library m fx (.foreign configure) c x y := by
  obtain ⟨c,_,⟨out,_,args⟩,run⟩ := h
  cases b <;> exact ⟨c,args.1,args.2.1,args.2.2.1,out,run⟩

theorem Batch.requested (h : Batch m fx b a r t 6 x y) :
    ∃ c, c.arg 0 = r 5 ∧
      c.arg 1 = .flag b ∧
      c.arg 2 = r 4 ∧
      r 6 = c.out ∧
      Run library m fx (.foreign construct) c x y := by
  obtain ⟨c,_,⟨out,_,args⟩,run⟩ := h
  cases b <;> exact ⟨c,args.1,args.2.1,args.2.2.1,out,run⟩

theorem Batch.lookup (h : Batch m fx b a r t 2 x y) :
    ∃ c, c.arg 1 = a.arg 2 ∧
      c.arg 2 = depth b a ∧
      c.arg 3 = .word (slots b r) ∧
      c.arg 4 = (r 6).get 0 ∧
      c.arg 5 = (r 6).get 1 ∧
      c.arg 6 = (proof b a).get 1 ∧
      r 2 = c.out ∧
      Run library m fx (.body stacked.id) c x y := by
  obtain ⟨c,_,⟨out,_,args⟩,run⟩ := h
  cases b <;> by_cases hb : (r 4).tag = 1 <;>
    exact ⟨c,args.1,args.2.1,by simpa only [slots,eval,hb,↓reduceIte] using! args.2.2.1,args.2.2.2.1,args.2.2.2.2.1,args.2.2.2.2.2.1,out,run⟩

theorem Batch.separate (h : Batch m fx b a r t 7 x y) :
    ∃ c, c.arg 0 = r 2 ∧
      c.arg 1 = .word (cut b a) ∧
      c.arg 2 = .word (exponent b a) ∧
      r 7 = c.out ∧
      Run library m fx (.foreign splitPoint) c x y := by
  obtain ⟨c,_,⟨out,_,args⟩,run⟩ := h
  cases b <;> exact ⟨c,args.1,args.2.1,args.2.2.1,out,run⟩

theorem Batch.query (h : Batch m fx b a r t 8 x y) :
    ∃ c, c.arg 0 = (a.arg 2).get 0 ∧
      c.arg 1 = (a.arg 2).get 1 ∧
      c.arg 2 = (r 7).get 0 ∧
      r 8 = c.out ∧
      Run library m fx (.foreign pull) c x y := by
  obtain ⟨c,_,⟨out,_,args⟩,run⟩ := h
  cases b <;> exact ⟨c,args.1,args.2.1,args.2.2.1,out,run⟩

theorem Batch.verified (h : Batch m fx b a r t 9 x y) :
    ∃ c, c.arg 0 = r 8 ∧
      c.arg 1 = (a.arg 2).get 1 ∧
      c.arg 2 = .word (slots b r) ∧
      c.arg 3 = (r 7).get 1 ∧
      c.arg 4 = (proof b a).get 2 ∧
      c.arg 5 = ((proof b a).get 1).get 3 ∧
      r 9 = c.out ∧
      Run library m fx (.foreign verify) c x y := by
  obtain ⟨c,_,⟨out,_,args⟩,run⟩ := h
  cases b <;> by_cases hb : (r 4).tag = 1 <;>
    exact ⟨c,args.1,args.2.1,by simpa only [slots,eval,hb,↓reduceIte] using! args.2.2.1,args.2.2.2.1,args.2.2.2.2.1,args.2.2.2.2.2.1,out,run⟩

theorem Batch.published (h : Batch m fx b a r t 3 x y) :
    ∃ c, c.arg 1 = HayateRustOrdinary.label (values b) ∧
      c.arg 2 = (proof b a).get 2 ∧
      r 3 = c.out ∧
      Run library m fx (.foreign appendMessage) c x y := by
  obtain ⟨c,_,⟨out,_,args⟩,run⟩ := h
  cases b <;> exact ⟨c,args.1,args.2.1,out,run⟩

theorem Batch.returned (h : Batch m fx b a r t 11 x y) :
    ∃ c, a.out = (r 8).get 0 ∧
      Run library m fx (.foreign ret) c x y := by
  obtain ⟨c,_,⟨_,_,args⟩,run⟩ := h
  cases b <;> exact ⟨c,args.1,run⟩

theorem Direct.decimals (h : Direct m fx b a r t 2 x y) :
    ∃ c, c.arg 0 = a.arg 1 ∧
      r 2 = c.out ∧
      Run library m fx (.foreign digits) c x y := by
  obtain ⟨c,_,⟨out,_,args⟩,run⟩ := h
  cases b <;> exact ⟨c,args.1,out,run⟩

theorem Direct.radix (h : Direct m fx b a r t 3 x y) :
    ∃ c, c.arg 0 = a.arg 1 ∧
      r 3 = c.out ∧
      Run library m fx (.foreign special) c x y := by
  obtain ⟨c,_,⟨out,_,args⟩,run⟩ := h
  cases b <;> exact ⟨c,args.1,out,run⟩

theorem Direct.counted (h : Direct m fx b a r t 4 x y) :
    ∃ c, c.arg 0 = r 2 ∧
      c.arg 1 = r 3 ∧
      c.arg 2 = .flag b ∧
      c.arg 3 = .word ((a.arg 5).get 0).len ∧
      r 4 = c.out ∧
      Run library m fx (.foreign borrowCount) c x y := by
  obtain ⟨c,_,⟨out,_,args⟩,run⟩ := h
  cases b <;> exact ⟨c,args.1,args.2.1,args.2.2.1,args.2.2.2.1,out,run⟩

theorem Direct.posted (h : Direct m fx b a r t 5 x y) :
    ∃ c, c.arg 1 = HayateRustOrdinary.label (singles b) ∧
      c.arg 2 = (a.arg 5).get 0 ∧
      r 5 = c.out ∧
      Run library m fx (.foreign appendMessage) c x y := by
  obtain ⟨c,_,⟨out,_,args⟩,run⟩ := h
  cases b <;> exact ⟨c,args.1,args.2.1,out,run⟩

theorem Direct.ordered (h : Direct m fx b a r t 7 x y) :
    ∃ c, c.arg 0 = initial b a ∧
      c.arg 1 = other b a ∧
      c.arg 2 = a.arg 2 ∧
      c.arg 3 = (a.arg 5).get 0 ∧
      r 7 = c.out ∧
      Run library m fx (.foreign concat) c x y := by
  obtain ⟨c,_,⟨out,_,args⟩,run⟩ := h
  cases b <;> exact ⟨c,args.1,args.2.1,args.2.2.1,args.2.2.2.1,out,run⟩

theorem Direct.requested (h : Direct m fx b a r t 8 x y) :
    ∃ c, c.arg 0 = a.arg 1 ∧
      c.arg 1 = .flag b ∧
      c.arg 2 = r 3 ∧
      r 8 = c.out ∧
      Run library m fx (.foreign construct) c x y := by
  obtain ⟨c,_,⟨out,_,args⟩,run⟩ := h
  cases b <;> exact ⟨c,args.1,args.2.1,args.2.2.1,out,run⟩

theorem Direct.lookup (h : Direct m fx b a r t 6 x y) :
    ∃ c, c.arg 1 = a.arg 3 ∧
      c.arg 2 = r 7 ∧
      c.arg 3 = (r 8).get 0 ∧
      c.arg 4 = (r 8).get 1 ∧
      c.arg 5 = (a.arg 5).get 1 ∧
      r 6 = c.out ∧
      Run library m fx (.body HayateRustSource.lookup.id) c x y := by
  obtain ⟨c,_,⟨out,_,args⟩,run⟩ := h
  cases b <;> exact ⟨c,args.1,args.2.1,args.2.2.1,args.2.2.2.1,args.2.2.2.2.1,out,run⟩

theorem Direct.returned (h : Direct m fx b a r t 9 x y) :
    ∃ c, a.out = r 6 ∧
      Run library m fx (.foreign ret) c x y := by
  obtain ⟨c,_,⟨_,_,args⟩,run⟩ := h
  cases b <;> exact ⟨c,args.1,run⟩
def baseStack (a : Call α) : Value α :=
  .fields [a.arg 1,a.arg 2,(a.arg 1).get 1]

def helperStack (a : Call α) : Value α :=
  .fields [a.arg 1,.word (((a.arg 2).num + (width (a.arg 1)).log2)%2^64),(a.arg 1).get 1]

def sourceContext := ((library stacked.id).sites 3).target
def slotCommitments := ((library stacked.id).sites 1).target

structure Inner (batch : Bool) (a c : Call α) : Prop where
  requests : c.arg 3 = a.arg (if batch then 4 else 3)
  affine : c.arg 4 = a.arg (if batch then 5 else 4)
  proof : c.arg 5 = a.arg (if batch then 6 else 5)
  unmasked : (c.arg 6).tag = 0
  returned : a.out = c.out.get (if batch then 1 else 2)

def Straight (m : Model α) (fx : Effects α S) (a : Call α) (x y : S) :=
  ∃ c exit z, Inner false a c ∧ c.arg 1 = a.arg 1 ∧ c.arg 2 = a.arg 2 ∧
    Run library m fx (.body (lookupId false)) c x z ∧ fx.leaf ret exit z y

theorem ordinary (h : Run library m fx (.body HayateRustSource.lookup.id) a x y) :
    Straight m fx a x y := by
  obtain ⟨r,t,trace,seq⟩ := decompose h
  have order : Follows (path [1,2]) t := HayateRustSource.lookup.order (active trace)
  obtain ⟨z,⟨c,_,⟨out,_,args⟩,call⟩,next⟩ := (seq _ order).next
  obtain ⟨_,⟨exit,_,⟨_,_,end'⟩,finish⟩,last⟩ := next.next
  have eq : a.out = (r 1).get 2 := end'.1
  have clear : c.arg 6 = .variant 0 [] := args.2.2.2.2.2.1
  rw [← last.done]
  exact ⟨c,exit,z,⟨args.2.2.1,args.2.2.2.1,args.2.2.2.2.1,by rw [clear];rfl,
    eq.trans (congrArg (fun v : Value α => v.get 2) out)⟩,args.1,args.2.1,call,leaf finish⟩

def Stacked (m : Model α) (fx : Effects α S) (a : Call α) (x y : S) :=
  ∃ (ctx roots refs c exit : Call α) (u v x' z : S),
    ctx.arg 0 = baseStack a ∧ Run library m fx sourceContext ctx x u ∧
    roots.arg 0 = ctx.out ∧ roots.arg 1 = a.arg 3 ∧
    Run library m fx slotCommitments roots u v ∧
    refs.arg 0 = baseStack a ∧ refs.arg 1 = roots.out ∧
    fx.leaf repeated refs v x' ∧
    Inner true a c ∧ c.arg 1 = helperStack a ∧ c.arg 2 = refs.out ∧
    Run library m fx (.body (lookupId true)) c x' z ∧ fx.leaf ret exit z y

theorem stack (h : Run library m fx (.body stacked.id) a x y) :
    Stacked m fx a x y := by
  obtain ⟨r,t,trace,seq⟩ := decompose h
  have order : Follows (path [3,1,4,2,5]) t := stacked.order (active trace)
  obtain ⟨u,⟨ctx,_,⟨c0,_,c1⟩,context⟩,next⟩ := (seq _ order).next
  obtain ⟨v,⟨cs,_,⟨d0,_,d1⟩,commit⟩,next⟩ := next.next
  obtain ⟨x',⟨refs,_,⟨r0,_,r1⟩,select⟩,next⟩ := next.next
  obtain ⟨z,⟨c,_,⟨out,_,args⟩,call⟩,next⟩ := next.next
  obtain ⟨_,⟨exit,_,⟨_,_,end'⟩,finish⟩,last⟩ := next.next
  have eq : a.out = (r 2).get 1 := end'.1
  have clear : c.arg 6 = .variant 0 [] := args.2.2.2.2.2.1
  rw [← last.done]
  exact ⟨ctx,cs,refs,c,exit,u,v,x',z,c1.1,context,d1.1.trans c0,d1.2.1,commit,
    r1.1,r1.2.1.trans d0,leaf select,
    ⟨args.2.2.1,args.2.2.2.1,args.2.2.2.2.1,by rw [clear];rfl,
      eq.trans (congrArg (fun v : Value α => v.get 1) out)⟩,
    args.1,args.2.1.trans r0,call,leaf finish⟩
def digitName := "HasteBoots virtual-input radix decomposition v16"

theorem Direct.bind_input (h : Direct m fx b a r t 1 x y) :
    ∃ c, c.arg 1 = a.arg 1 ∧ c.arg 2 = a.arg 2 ∧ c.arg 3 = a.arg 3 ∧
      Run library m fx (.body virtualBind.id) c x y := by
  obtain ⟨c,_,⟨_,_,args⟩,run⟩ := h
  cases b <;> exact ⟨c,args.1,args.2.1,args.2.2.1,run⟩

def DigitNotice (m : Model α) (fx : Effects α S) (c : Call α) (x y : S) :=
  ∃ u v w z, ∃ refs src help exit : Call α, ∃ msg,
    refs.arg 0 = c.arg 4 ∧ Run library m fx (HayateRustGkr.families false) refs x u ∧
    src.arg 0 = c.arg 2 ∧ Run library m fx (HayateRustGkr.context false) src u v ∧
    help.arg 0 = c.arg 3 ∧ Run library m fx (HayateRustGkr.context false) help v w ∧
    Post fx digitName msg w z ∧ fx.leaf ret exit z y

theorem digit_notice (h : Run library m fx (.body virtualBind.id) a x y) :
    DigitNotice m fx a x y := by
  obtain ⟨r,t,rec',seq⟩ := decompose h
  have ord : Follows (path [1,2,3,4,5]) t := virtualBind.order (active rec')
  obtain ⟨u,⟨refs,_,⟨_,_,xx⟩,rs⟩,next⟩ := (seq _ ord).next
  obtain ⟨v,⟨src,_,⟨_,_,vv⟩,ctx⟩,next⟩ := next.next
  obtain ⟨w,⟨help,_,⟨_,_,ww⟩,helper⟩,next⟩ := next.next
  obtain ⟨z,⟨msg,_,⟨_,_,zz⟩,post⟩,next⟩ := next.next
  obtain ⟨_,⟨exit,_,_,finish⟩,last⟩ := next.next
  rw [← last.done]
  exact ⟨u,v,w,z,refs,src,help,exit,msg.arg 2,xx.1,rs,vv.1,ctx,ww.1,helper,
    ⟨msg,zz.1,rfl,leaf post⟩,leaf finish⟩
end FormalProof4FHE.HasteBoots.HayateRustVirtual
