module
public import FormalProof4FHE.HasteBoots.HayateLeafPages
public import FormalProof4FHE.HasteBoots.HayateClaimCheck

@[expose] public section
/-!
# Numerical acceptance for the two logged proof segments

The verifier checks equations on the child and on the numbered
parent declarations. It does not compare a private registry view
with the child or quantify over a list of possible openings.
-/
namespace FormalProof4FHE.HasteBoots.HayateLeafCheck

open HayateByteDomain (left)
open HayateNamed (aligned passes)
open HayateLookupRequests (Spec)
open HayateLeafPages (Equations Pages)
open HayateOpeningIndex (beginAt)
open HayateCommitted (suffix)
open HayateStage (mainBill keyBill)
open HayateArchive (Book State cache ids tapes flagged)
open HayateObserved (Packet)
open HayateClaimBinding (Binding)
open HayateHistory (read)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open WhirMultiProof (Collision)
open HayateRole (Role)
open HayateRolePrefix (Early Late)
open HayateStagePrefix (Format)
open HayateCircuit (Claim Reading)
open HayateCertified (Certificate)
open HayateRebase (Update result)
open HayatePublication (Index)
open HayateSubmissions (Fields)
open HayatePublicMessages (Contents sent)
open HayateExecution (bill)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000

section Role
variable {P X Y : Type} {k r d g j n : ℕ} {bs xs ys : List Bool}
    {goal : Claim k → Prop} {v : P → Role r d g j n bs X Y xs ys}
    {h : Reading v goal} {cert : Certificate h}
    {u : Update cert} {a : Early v} {b : Late v}
    {fmt : Format d r bs} {s : Contents fmt} {f : Fields u a b}

variable {w : ℕ} (spec : Fin (j+1) → Spec w) (lift : Bool)

def Sufficient (rule : Binding s f) :=
  ∀ x p c db l, Pages spec lift rule x p c db l →
    passes (s.wrap x) (v p) (result (v p) l True)

variable {m : ℕ} (rule : Binding s f) (x : s.Source) (p : P) (claim : Claim k)
    (rdr : Book m) (domain : 34 ≤ m) (off : ℕ)

def inspected :=
  let l := tapes rdr domain off (bill v)
  let t := s.wrap x
  aligned (v := v) t p l ∧
  t.sent.check.verify (cache rdr) (suffix (v p) l) ∧ t.pins (rule.pub claim) (cache rdr) ∧
  ∀ i : Index v, ∃ z,
    (read (left m (ids rdr domain off (bill v) i))).read (cache rdr) = some z ∧
    rule.present (cache rdr) claim z (l.take i.val) ∧
    rule.parse i z (l.take i.val) = some (sent s f x p (l.take i.val)) ∧
    (i.val = beginAt xs j n ys → Equations spec lift (v p) l z)

theorem checked (enough : Sufficient spec lift rule)
    (ok : inspected spec lift rule x p claim rdr domain off) :
    HayateClaimCheck.inspected rule x p claim rdr domain off := by
  obtain ⟨agree,verified,pins,pages⟩ := ok
  refine ⟨agree,enough _ _ claim (cache rdr) _ ?_,verified,pins,?_⟩
  · have len : (tapes rdr domain off (bill v)).length = (bill v).length :=
      by rw [tapes,List.length_ofFn]
    refine ⟨len,?_⟩
    intro i
    obtain ⟨z,_,pres,parse,leaf⟩ := pages i
    refine ⟨z,⟨pres,?_⟩,parse⟩
    dsimp only
    rw [List.length_take,len,min_eq_left i.isLt.le]
    exact leaf
  intro i
  obtain ⟨z,read,pres,parse,_⟩ := pages i
  exact ⟨z,read,pres,parse⟩

end Role

variable {m k r : ℕ} {S P P' : Type} {prof : Protocol16BlowupProfile}
variable {X Y X' Y' : Type} {g n g' n' : ℕ} {xs ys xs' ys' : List Bool}
    {v : P → Role r 18 g 17 n (mainBill r) X Y xs ys}
    {w : P' → Role (26*k+13) 11 g' 12 n' keyBill X' Y' xs' ys'}
    {main : Reading v (@Claim.main k)} {key : Reading w (@Claim.key k)}
    {cert : Certificate main} {cert' : Certificate key}
    {u : Update cert} {u' : Update cert'}
    {a : Early v} {b : Late v} {a' : Early w} {b' : Late w}
    (size : r ≤ 138*1024+192) (small : k ≤ 1024)
    {first : Fields u a b} {second : Fields u' a' b'}
    (rot : Binding (HayatePublicMessages.main prof size small) first)
    (sw : Binding (HayatePublicMessages.key prof size small) second)
    (pre : Bool) (domain : 34 ≤ m) (out : Packet S P P' prof r k)

def complete (z : State m S) :=
  let value := out z.1
  HayateScheduleCheck.scheduled prof pre k z.2 ∧
  ∃ t, value.2 = some t ∧
    inspected HayateLookupRequests.main true rot (t.main,t.key) t.rotation value.1 z.2 domain 0 ∧
    inspected HayateLookupRequests.key false sw (t.main,t.key) t.switching value.1 z.2 domain (bill v).length

def included (z : State m S) :=
  flagged (bill v) (bill w) z.2 ∨ Collision (cache z.2) ∨ complete size small rot sw pre domain out z

def accept (verify : S → Prop) (z : State m S) :=
  verify z.1 ∧ included size small rot sw pre domain out z

variable (primary : Sufficient HayateLookupRequests.main true rot)
    (secondary : Sufficient HayateLookupRequests.key false sw)

include primary secondary

theorem covers (z : State m S) (ok : included size small rot sw pre domain out z) :
    HayateClaimCheck.included size small rot sw pre domain out z := by
  refine ok.imp_right (fun h => h.imp_right ?_)
  rintro ⟨schedule,t,e,fwd,back⟩
  exact ⟨schedule,t,e,checked _ _ _ _ _ _ _ _ _ primary fwd,
    checked _ _ _ _ _ _ _ _ _ secondary back⟩

variable {B : Type} [Fintype B] [DecidableEq B] {l : ℕ}
    (mch : HayateXofReader.Verifier m S) (steps : ℕ) (p : HayateLong.Circuit m l B) (q : ℕ)
    (init : HayateClean.Work (HayateByteDomain.D m) (HayateByteDomain.X m) B → S)
    (verify : S → Prop)
    (ready : HayateFinitePath.Reads (HayateArchive.capture mch) steps
      (HayateArchive.boot init) (fun z => verify z.1))
    (c : State m S → Claim k)

include ready in
theorem transfer
    (bound : HayateFull.Integrity (HayateArchive.capture mch) steps p q (HayateArchive.boot init)
      (HayateClaimCheck.accept size small rot sw pre domain out verify) c) :
    HayateFull.Integrity (HayateArchive.capture mch) steps p q (HayateArchive.boot init)
      (accept size small rot sw pre domain out verify) c :=
  HayateDecodedCheck.secured _ _ _ _ _ _ ready c _ _
    (covers size small rot sw pre domain out primary secondary) bound

end
end FormalProof4FHE.HasteBoots.HayateLeafCheck
