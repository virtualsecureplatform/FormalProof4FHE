module
public import FormalProof4FHE.HasteBoots.HayateClaimBinding
public import FormalProof4FHE.HasteBoots.HayateCheckedSecurity

@[expose] public section
/-!
# Verification by public key comparisons and claim reads

No separate check of the circuit certificate is required. Each
public row is determined by the claim, and each page must supply
that same claim. All transcript reads use the recorded log.
-/
namespace FormalProof4FHE.HasteBoots.HayateClaimCheck

open HayateByteDomain (left)
open HayateNamed (aligned)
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

variable {m : ℕ} (rule : Binding s f) (x : s.Source) (p : P) (claim : Claim k)
    (rdr : Book m) (domain : 34 ≤ m) (off : ℕ)

def inspected :=
  let l := tapes rdr domain off (bill v)
  let t := s.wrap x
  aligned (v := v) t p l ∧ HayateNamed.passes t (v p) (result (v p) l True) ∧
  t.sent.check.verify (cache rdr) (suffix (v p) l) ∧ t.pins (rule.pub claim) (cache rdr) ∧
  ∀ i : Index v, ∃ z,
    (read (left m (ids rdr domain off (bill v) i))).read (cache rdr) = some z ∧
    rule.present (cache rdr) claim z (l.take i.val) ∧
    rule.parse i z (l.take i.val) = some (sent s f x p (l.take i.val))

theorem displayed (ok : inspected rule x p claim rdr domain off) :
    HayateDecodedCheck.displayed s f rule.parse x p claim rdr domain off := by
  obtain ⟨agree,accepted,verified,pins,pages⟩ := ok
  refine ⟨⟨agree,accepted,verified,rule.pub claim,pins,?_⟩,?_⟩
  · refine rule.proves claim x p _ (cache rdr) (by rw [tapes,List.length_ofFn]) ?_
    intro i
    obtain ⟨z,_,h,e⟩ := pages i
    exact ⟨z,h,e⟩
  intro i
  obtain ⟨z,r,_,e⟩ := pages i
  exact ⟨z,r,e⟩

end Role

variable {m k r : ℕ} {S P P' : Type} {prof : Protocol16BlowupProfile}
variable {X Y X' Y' : Type} {g j n g' j' n' : ℕ} {xs ys xs' ys' : List Bool}
    {v : P → Role r 18 g j n (mainBill r) X Y xs ys}
    {w : P' → Role (26*k+13) 11 g' j' n' keyBill X' Y' xs' ys'}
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
    inspected rot (t.main,t.key) t.rotation value.1 z.2 domain 0 ∧
    inspected sw (t.main,t.key) t.switching value.1 z.2 domain (bill v).length

def included (z : State m S) :=
  flagged (bill v) (bill w) z.2 ∨ Collision (cache z.2) ∨ complete size small rot sw pre domain out z

def accept (verify : S → Prop) (z : State m S) :=
  verify z.1 ∧ included size small rot sw pre domain out z

theorem covers (z : State m S) (ok : included size small rot sw pre domain out z) :
    HayateDecodedCheck.included size small first second rot.parse sw.parse pre domain out z := by
  refine ok.imp_right (fun h => h.imp_right ?_)
  rintro ⟨schedule,t,e,fwd,back⟩
  exact ⟨schedule,t,e,displayed _ _ _ _ _ _ _ fwd,displayed _ _ _ _ _ _ _ back⟩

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
      (HayateDecodedCheck.accept size small first second rot.parse sw.parse pre domain out verify) c) :
    HayateFull.Integrity (HayateArchive.capture mch) steps p q (HayateArchive.boot init)
      (accept size small rot sw pre domain out verify) c :=
  HayateDecodedCheck.secured _ _ _ _ _ _ ready c _ _
    (covers size small rot sw pre domain out) bound

end
end FormalProof4FHE.HasteBoots.HayateClaimCheck
