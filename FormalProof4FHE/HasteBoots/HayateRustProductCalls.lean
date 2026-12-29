module
public import FormalProof4FHE.HasteBoots.HayateRustVerifiers

@[expose] public section
/-!
# Arguments and ordering of the shared product calls

In both roles the number of factors is computed from the actual
digit count. The fold and the product verifier meet at one vector
of powers. Product queries are retained for the opening stages.
-/
namespace FormalProof4FHE.HasteBoots.HayateRustProductCalls

open HayateRustCalls HayateRustFlow HayateRustRun HayateRustChain HayateRustSource
open HayateRustEntry (Entry)
open HayateRustRoles (singleGate)
open HayateRustDeferred (path)
open HayateRustSchedule (extension)
open HayateRustVerifiers

set_option maxHeartbeats 3200000
set_option maxRecDepth 26000

variable {α S : Type} {m : Model α} {fx : Effects α S} {a : Call α} {r : Local α}
    {t : List (Event (Call α))} {b : Bool} {k : Entry} {x y z : S}

variable {c : Call α}

def prior : Bool → Entry → Plan
  | true, .general17 => path [1,2,3,25,26,32,33,31] ++ [⟨[4],[29]⟩] ++ path [5,21,6,7]
  | true, _ => path [1,2,3,18,19,26,27] ++ [⟨[4],[23]⟩] ++ path [16,5,6]
  | false, _ => path [1,18,19,2,24] ++ [⟨[3,4],[16]⟩,⟨[],[5]⟩]

def cyclePlan : Bool → Plan
  | true => []
  | false => path [6,7,25]

def tauId (b : Bool) (k : Entry) := offset b k (0,7,8) (0,8)
def formId (b : Bool) (k : Entry) := offset b k (0,8,9) (0,9)
def answerId (b : Bool) (k : Entry) := offset b k (13,9,10) (9,10)
def postId (b : Bool) (k : Entry) := offset b k (0,10,11) (0,11)

def calls (b : Bool) (k : Entry) : Plan :=
  cyclePlan b ++ ([⟨[],[tauId b k]⟩,⟨[4],[formId b k]⟩] ++ path [answerId b k,postId b k])

def degree (b : Bool) (k : Entry) (r : Local α) :=
  let x := r (countId b k)
  if b then Value.word ((2*x.num) % 2^64) else x

def productProof (b : Bool) (a : Call α) := (packet b a).get (if b then 4 else 2)

abbrev shapeName (b : Bool) := if b then "snarks::packed_pbs::canonical::shape" else
  "snarks::packed_key_switch::product_shape_dimensions"

abbrev validation := "pcs::matrix_weighted::backend::CanonicalPcs::validate_values"

structure Folded (m : Model α) (b : Bool) (k : Entry) (a c : Call α)
    (r : Local α) : Prop where
  count : c.arg 1 = .word (gates b k a)
  dimension : c.arg 2 = m.named extension
  flag : c.arg 3 = .flag b
  result : r (tauId b k) = c.out

structure Built (b : Bool) (k : Entry) (a c : Call α) (r : Local α) : Prop where
  rows : c.arg 0 = ((params b a).get 1).get 0
  width : c.arg 1 = ((params b a).get 0).get 1
  count : c.arg 2 = degree b k r
  result : r (formId b k) = c.out

structure Checked (b : Bool) (k : Entry) (a c : Call α) (r : Local α) : Prop where
  given : c.arg 1 = (params b a).get 0
  shape : c.arg 2 = r (formId b k)
  proofs : c.arg 3 = productProof b a
  powers : c.arg 4 = r (tauId b k)
  count : c.arg 5 = degree b k r
  result : r (answerId b k) = c.out
theorem batched (batch : singleGate k = false)
    (h : Chain (At m fx b k a r t) (head b k) x y) :
    ∃ u v l j s w d f e, Chain (At m fx b k a r t) (prior b k) x u ∧
      Chain (At m fx b k a r t) (cyclePlan b) u v ∧
      Folded m b k a d r ∧ Run library m fx (.body taus.id) d v l ∧
      Many (At m fx b k a r t) [4] l j ∧
      Built b k a f r ∧ Run library m fx (.foreign (shapeName b)) f j s ∧
      Checked b k a e r ∧ Run library m fx (.body checks.id) e s w ∧
      At m fx b k a r t (postId b k) w y := by
  have eq : head b k = prior b k ++ calls b k := by
    cases b <;> cases k <;> first | rfl | cases batch
  rw [eq] at h
  obtain ⟨u,left,right⟩ := h.split
  obtain ⟨v,loops,right⟩ := right.split
  obtain ⟨l,⟨d,_,⟨od,_,dc⟩,rd⟩,rest⟩ := right.next
  obtain ⟨j,s,vals,⟨f,_,⟨of',_,fc⟩,rf⟩,rest⟩ := rest.until
  obtain ⟨w,⟨e,_,⟨oe,_,ec⟩,re⟩,rest⟩ := rest.next
  obtain ⟨z,last,done⟩ := rest.next
  rw [← done.done]
  refine ⟨u,v,l,j,s,w,d,f,e,left,loops,?_,?_,vals,?_,?_,?_,?_,last⟩
  · cases b <;> cases k <;> first
      | (solve | cases batch)
      | exact ⟨dc.1,dc.2.1,dc.2.2.1,od⟩
  · cases b <;> cases k <;> first | exact rd | cases batch
  · cases b <;> cases k <;> first | (solve | cases batch) | exact ⟨fc.1,fc.2.1,fc.2.2.1,of'⟩
  · cases b <;> cases k <;> first | exact rf | cases batch
  · cases b <;> cases k <;> first
      | (solve | cases batch)
      | exact ⟨ec.1,ec.2.1,ec.2.2.1,ec.2.2.2.1,ec.2.2.2.2.1,oe⟩
  · cases b <;> cases k <;> first | exact re | cases batch

theorem validated (h : At m fx b k a r t 4 x y) :
    ∃ c, Run library m fx (.foreign validation) c x y := by
  obtain ⟨c,_,_,run⟩ := h
  cases b <;> cases k <;> exact ⟨c,run⟩
abbrev canonical := "snarks::packed_relation::canonical_shape"
abbrev singleClaim := "snarks::packed_relation::single_claim"
def setupPlan := path [3,7] ++ [⟨[5],[4]⟩]

theorem related (h : Run library m fx (.body relation.id) a x y) :
    ∃ r t u v z n p c,
      Chain (Child library m fx relation.id a r t) setupPlan x u ∧
      (∃ s s', Run library m fx (.foreign canonical) n s s') ∧
      n.arg 0 = a.arg 1 ∧
      Run library m fx (.body zero.id) p u v ∧ p.arg 1 = n.out ∧ p.arg 2 = (a.arg 3).get 0 ∧
      Run library m fx (.foreign HayateRustChecks.subclaim) c v z ∧
      c.arg 0 = p.out ∧ c.arg 1 = n.out ∧ c.arg 2 = (a.arg 3).get 1 ∧
      Chain (Child library m fx relation.id a r t) (path [6,8,9]) z y ∧
      ∃ d x' y', Run library m fx (.foreign singleClaim) d x' y' ∧
        d.arg 0 = p.out.get 0 ∧ d.arg 1 = (a.arg 3).get 1 ∧ a.out = d.out := by
  obtain ⟨r,t,tr,seq⟩ := decompose h
  have ord : Follows (setupPlan ++ path [1,2,6,8,9]) t :=
    relation.order (HayateRustDeferred.active tr)
  obtain ⟨u,front,tail⟩ := (seq _ ord).split
  obtain ⟨_,_,next⟩ := front.next
  obtain ⟨_,⟨n,_,⟨rn,_,ns⟩,norm⟩,_⟩ := next.next
  obtain ⟨v,⟨p,_,⟨rp,_,ps⟩,check⟩,tail⟩ := tail.next
  obtain ⟨z,⟨c,_,⟨_,_,cs⟩,final⟩,rest⟩ := tail.next
  obtain ⟨x',_,next⟩ := rest.next
  obtain ⟨y',⟨d,_,⟨rd,_,ds⟩,issued⟩,last⟩ := next.next
  obtain ⟨_,⟨_,_,⟨_,_,ret⟩,_⟩,_⟩ := last.next
  exact ⟨r,t,u,v,z,n,p,c,front,⟨_,_,norm⟩,ns.1,check,ps.1.trans rn,ps.2.1,
    final,cs.1.trans rp,cs.2.1.trans rn,cs.2.2.1,rest,d,x',y',issued,
    ds.1.trans (congrArg (·.get 0) rp),ds.2.1,ret.1.trans rd⟩

def initial : Bool → Plan
  | true => path [1,2,3,4,5,6,28,29,7,8,9,10,11,12]
  | false => path [24,1,2,3] ++ [⟨[4],[5]⟩] ++ path [6,7,25,8]

def directTail (b : Bool) := path [if b then 24 else 18]
def directForm (b : Bool) := if b then 25 else 19
def directAnswer (b : Bool) := if b then 13 else 9

theorem standalone (h : Chain (At m fx b .direct16 a r t) (head b .direct16) x y) :
    ∃ u v z z' f p,
      Chain (At m fx b .direct16 a r t) (initial b) x u ∧
      Run library m fx (.foreign (shapeName b)) f u v ∧
      f.arg 0 = ((params b a).get 1).get 0 ∧
      f.arg 1 = ((params b a).get (if b then 0 else 1)).get 1 ∧
      f.arg 2 = degree b .direct16 r ∧ r (directForm b) = f.out ∧
      Run library m fx (.body relation.id) p v z ∧
      p.arg 1 = f.out ∧ p.arg 3 = productProof b a ∧
      r (answerId b .direct16) = p.out ∧
      (z = z' ∨ ∃ actual rr tt, Chain (Child library m fx hadamard.id actual rr tt)
        (path [2]) z z') ∧
      Chain (At m fx b .direct16 a r t) (directTail b) z' y := by
  have eq : head b .direct16 = initial b ++
      (path [directForm b,directAnswer b] ++ directTail b) := by cases b <;> rfl
  rw [eq] at h
  obtain ⟨u,left,right⟩ := h.split
  obtain ⟨v,⟨f,_,⟨rf,_,fs⟩,builder⟩,right⟩ := right.next
  obtain ⟨z,⟨c,_,⟨rc,_,cs⟩,run⟩,right⟩ := right.next
  cases b
  · exact ⟨u,v,z,z,f,c,left,builder,fs.1,fs.2.1,fs.2.2.1,rf,run,
      cs.1.trans rf,cs.2.1,rc,.inl rfl,right⟩
  change Run _ _ _ (.body hadamard.id) _ _ _ at run
  obtain ⟨s,es,tr,seq⟩ := decompose run
  obtain ⟨z',⟨p,_,⟨rp,_,ps⟩,child⟩,done⟩ := (seq _ tr.order).next
  obtain ⟨_,⟨_,_,⟨_,_,rs⟩,_⟩,_⟩ := done.next
  exact ⟨u,v,z',z,f,p,left,builder,fs.1,fs.2.1,fs.2.2.1,rf,child,
    ps.1.trans (cs.1.trans rf),ps.2.2.1.trans cs.2.2.1,rc.trans (rs.1.trans rp),
    .inr ⟨c,s,es,done⟩,right⟩
end FormalProof4FHE.HasteBoots.HayateRustProductCalls
