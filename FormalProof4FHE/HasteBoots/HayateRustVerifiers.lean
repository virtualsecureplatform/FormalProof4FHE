module
public import FormalProof4FHE.HasteBoots.HayateRustVirtual
public import FormalProof4FHE.HasteBoots.HayateRustSchedule

@[expose] public section
/-!
# The two verifier paths around the radix lookup

Keep one set of call results and one sequence of states throughout
each role. The decomposition, digit count, submitted proof, opening
schedule and lookup come from that sequence.
-/
namespace FormalProof4FHE.HasteBoots.HayateRustVerifiers

open HayateRustCalls HayateRustFlow HayateRustRun HayateRustChain HayateRustSource
open HayateRustEntry (Entry)
open HayateRustRoles (singleGate keyId mainSlot keySlot)
open HayateRustDirect (decomp keyDigits)
open HayateRustDispatch (Configured)
open HayateRustChecks (digits directId batchId)
open HayateRustDeferred (path active)
open HayateRustSchedule (checker traitId)

set_option maxHeartbeats 3200000
set_option maxRecDepth 26000

variable {α S : Type} {m : Model α} {fx : Effects α S} {a : Call α} {r : Local α}
    {t : List (Event (Call α))} {b : Bool} {k : Entry} {x y z : S} {i : Nat}

abbrev digitMethod := "snarks::packed_decomposition::canonical::gkr::registry::digit_oracles"

def role (b : Bool) (k : Entry) := if b then k.inner else keyId (singleGate k)
def params (b : Bool) (a : Call α) := a.arg (if b then 0 else 1)
def setup (b : Bool) (a : Call α) := a.arg (if b then 1 else 2)
def packet (b : Bool) (a : Call α) := a.arg (if b then 3 else 6)
def gates (b : Bool) (k : Entry) (a : Call α) :=
  if singleGate k then 1 else (a.arg (if b then 2 else 3)).len
def opening (b : Bool) (k : Entry) (a : Call α) :=
  (packet b a).get (if b then mainSlot k else 5)
def comparisons (b : Bool) (a : Call α) := (packet b a).get (if b then 5 else 3)

def head : Bool → Entry → Plan
  | true, .direct16 => path [1,2,3,4,5,6,28,29,7,8,9,10,11,12,25,13,24]
  | true, .batch => path [1,2,3,18,19,26,27] ++ [⟨[4],[23]⟩] ++ path [16,5,6,7] ++ [⟨[4],[8]⟩] ++ path [9,10]
  | true, .general17 =>
    path [1,2,3,25,26,32,33,31] ++ [⟨[4],[29]⟩] ++ path [5,21,6,7,8] ++ [⟨[4],[9]⟩] ++ path [10,11]
  | false, .direct16 => path [24,1,2,3] ++ [⟨[4],[5]⟩] ++ path [6,7,25,8,19,9,18]
  | false, _ => path [1,18,19,2,24] ++ [⟨[3,4],[16]⟩] ++ path [5,6,7,25,8] ++ [⟨[4],[9]⟩] ++ path [10,11]

def beforeOpening : Bool → Entry → Plan
  | true, .direct16 => path [27,15,16,17] ++ [⟨[],[18,19]⟩,⟨[],[26]⟩,⟨[],[23]⟩]
  | true, .batch => path [25,12,22,24,20,21,17]
  | true, .general17 => path [13,14,22,15,16,34,30,27,28,24]
  | false, .direct16 => path [20,11,26,12,22,23,13] ++ [⟨[],[14,15]⟩,⟨[],[21]⟩,⟨[],[17]⟩]
  | false, _ => path [13,14,22,23,20,21,17]

def finish : Bool → Entry → Plan
  | true, .direct16 => path [22,30]
  | true, .batch => path [15,28]
  | true, .general17 => path [20,35]
  | false, .direct16 => path [27]
  | false, _ => path [26]

def offset (b : Bool) (k : Entry) (ms : Nat × Nat × Nat) (ks : Nat × Nat) :=
  if b then match k with
    | .direct16 => ms.1
    | .batch => ms.2.1
    | .general17 => ms.2.2
  else if singleGate k then ks.1 else ks.2

def configId (b : Bool) (k : Entry) := offset b k (5,18,25) (5,19)
def countId (b : Bool) (k : Entry) := offset b k (6,19,26) (3,18)
def compareId (b : Bool) (k : Entry) := offset b k (14,11,12) (10,12)
def checkId (b : Bool) (k : Entry) := offset b k (23,17,24) (17,17)
def openId (b : Bool) (k : Entry) := offset b k (21,14,19) (16,15)

def program (b : Bool) (k : Entry) :=
  head b k ++ (path [compareId b k] ++ (beforeOpening b k ++
    (path [openId b k] ++ finish b k)))

abbrev At (m : Model α) (fx : Effects α S) (b : Bool) (k : Entry) (a : Call α)
    (r : Local α) (t : List (Event (Call α))) := Child library m fx (role b k) a r t
theorem role_path (cfg : b = true → Configured true ((params b a).get 0))
    (h : Run library m fx (.body (role b k)) a x y) :
    ∃ r t, Record library m (role b k) a r t ∧ Chain (At m fx b k a r t) (program b k) x y := by
  obtain ⟨r,t,rec',seq⟩ := decompose h
  refine ⟨r,t,rec',seq _ ?_⟩
  cases b
  · cases k
    · exact key.routed (active rec')
    · exact keyBatch.routed (active rec')
    · exact keyBatch.routed (active rec')
  have config : (((a.arg 0).get 0).get 7).tag = 1 := (cfg rfl).scheme
  cases k
  · apply direct.routed
    refine accepts_narrow (f := fun g => g.admits (eval m a r g.expr).tag) ?_ rec'.control
    intro g _ ok
    unfold direct.lifting
    split
    next eq => simpa only [eq,eval,config] using ok
    · rfl
  · apply fused.routed
    refine accepts_narrow (f := fun g => g.admits (eval m a r g.expr).tag) ?_ rec'.control
    intro g _ ok
    unfold fused.lifting
    split
    next eq => simpa only [eq,eval,config] using ok
    · rfl
  · apply prefixed.routed
    refine accepts_narrow (f := fun g => g.admits (eval m a r g.expr).tag) ?_ rec'.control
    intro g _ ok
    unfold prefixed.lifting
    split
    next eq => simpa only [eq,eval,config] using ok
    · rfl
def Present (l : Nat) (plan : Plan) :=
  match plan with
  | [] => False
  | h :: t => h.2 = [l] ∨ Present l t

theorem from_path {R : Nat → S → S → Prop} {pl : Plan}
    (h : Chain R pl x y) (has : Present i pl) : ∃ u v, R i u v := by
  induction h with
  | nil => contradiction
  | cons _ mem call _ ih =>
    rcases has with eq|tail
    · rw [eq] at mem
      cases List.mem_singleton.mp mem
      exact ⟨_,_,call⟩
    · exact ih tail

theorem configured (h : Chain (At m fx b k a r t) (head b k) x y) :
    ∃ c u v, c.arg 0 = (setup b a).get 0 ∧ r (configId b k) = c.out ∧
      Run library m fx (.foreign (decomp b)) c u v := by
  have seen : Present (configId b k) (head b k) := by
    cases b <;> cases k <;> simp [Present,head,path,configId,offset,singleGate]
  obtain ⟨u,v,c,_,⟨out,_,args⟩,run⟩ := from_path h seen
  cases b <;> cases k <;> exact ⟨c,u,v,args.1,out,run⟩

theorem counted (h : Chain (At m fx b k a r t) (head b k) x y) :
    ∃ c u v, c.arg 0 = (if b then r (configId b k) else (setup b a).get 0) ∧
      r (countId b k) = c.out ∧
      Run library m fx (.foreign (if b then digits else keyDigits)) c u v := by
  have seen : Present (countId b k) (head b k) := by
    cases b <;> cases k <;> simp [Present,head,path,countId,offset,singleGate]
  obtain ⟨u,v,c,_,⟨out,_,args⟩,run⟩ := from_path h seen
  cases b <;> cases k <;> exact ⟨c,u,v,args.1,out,run⟩

def refId (b : Bool) := if b then 24 else 18
def firstRoots (b : Bool) (a : Call α) := (packet b a).get (if b then 1 else 0)

theorem referenced (h : Chain (At m fx b .direct16 a r t) (head b .direct16) x y) :
    ∃ c u v, c.arg 0 = (params b a).get 0 ∧ c.arg 1 = firstRoots b a ∧
      c.arg 2 = r (countId b .direct16) ∧ c.arg 3 = .flag b ∧
      r (refId b) = c.out ∧ Run library m fx (.foreign digitMethod) c u v := by
  have seen : Present (refId b) (head b .direct16) := by
    cases b <;> simp [Present,head,path,refId]
  obtain ⟨u,v,c,_,⟨out,_,args⟩,run⟩ := from_path h seen
  cases b <;> exact ⟨c,u,v,args.1,args.2.1,args.2.2.1,args.2.2.2.1,out,run⟩
theorem direct_compare
    (h : At m fx b .direct16 a r t (compareId b .direct16) x y) :
    ∃ c, c.arg 1 = r (configId b .direct16) ∧ c.arg 2 = (params b a).get 4 ∧
      c.arg 3 = (params b a).get 5 ∧ c.arg 4 =
        (let d := r (refId b)
         if b then .fields [d.get 0,d.get 1] else d.get 0) ∧
      c.arg 5 = comparisons b a ∧ r (compareId b .direct16) = c.out ∧
      Run library m fx (.body (directId b)) c x y := by
  obtain ⟨c,_,⟨out,_,args⟩,run⟩ := h
  cases b <;> exact ⟨c,args.1,args.2.1,args.2.2.1,args.2.2.2.1,args.2.2.2.2.1,out,run⟩

theorem batch_compare (multi : singleGate k = false)
    (h : At m fx b k a r t (compareId b k) x y) :
    ∃ c, c.arg 1 = r (configId b k) ∧ c.arg 2 = (params b a).get 0 ∧
      (b = true → c.arg 3 = ((setup b a).get 0).get 0) ∧
      HayateRustVirtual.gates b c = .word (gates b k a) ∧
      HayateRustVirtual.proof b c = comparisons b a ∧ r (compareId b k) = c.out ∧
      Run library m fx (.body (batchId b)) c x y := by
  obtain ⟨c,_,⟨out,_,args⟩,run⟩ := h
  cases k
  · contradiction
  · cases b
    · exact ⟨c,args.1,args.2.1,by simp,args.2.2.1,args.2.2.2.1,out,run⟩
    · exact ⟨c,args.1,args.2.1,fun _ => args.2.2.1,args.2.2.2.1,args.2.2.2.2.1,out,run⟩
  · cases b
    · exact ⟨c,args.1,args.2.1,by simp,args.2.2.1,args.2.2.2.1,out,run⟩
    · exact ⟨c,args.1,args.2.1,fun _ => args.2.2.1,args.2.2.2.1,args.2.2.2.2.1,out,run⟩

def Route (m : Model α) (fx : Effects α S) (b : Bool) (k : Entry)
    (a : Call α) (r : Local α) (t : List (Event (Call α))) (x y : S) :=
  ∃ u v w z,
    Chain (At m fx b k a r t) (head b k) x u ∧
    At m fx b k a r t (compareId b k) u v ∧
    Chain (At m fx b k a r t) (beforeOpening b k) v w ∧
    At m fx b k a r t (openId b k) w z ∧
    Chain (At m fx b k a r t) (finish b k) z y

theorem route (cfg : b = true → Configured true ((params b a).get 0))
    (h : Run library m fx (.body (role b k)) a x y) :
    ∃ r t, Record library m (role b k) a r t ∧ Route m fx b k a r t x y := by
  obtain ⟨r,t,tr,seq⟩ := role_path cfg h
  obtain ⟨u,pre,next⟩ := seq.split
  obtain ⟨v,call,next⟩ := next.next
  change Chain _ (beforeOpening b k ++ (path [openId b k] ++ finish b k)) v y at next
  obtain ⟨w,late,next⟩ := next.split
  obtain ⟨z,op,last⟩ := next.next
  exact ⟨r,t,tr,u,v,w,z,pre,call,late,op,last⟩
end FormalProof4FHE.HasteBoots.HayateRustVerifiers
