module
public import FormalProof4FHE.HasteBoots.HayateScheduleCheck

@[expose] public section
/-!
# Compact verification with direct checks of the submitted prefix

A parser reads only the recovered transcript and earlier tapes
of the active role. At each slot its output is compared directly
to the public messages of the actual packet. The test does not
ask for a binding proof, a representative execution or equality
of functions on hypothetical databases.
-/
namespace FormalProof4FHE.HasteBoots.HayateDecodedCheck

open InputIndexedOracle (Input World)
open HayateProfiles (Tape)
open HayateByteDomain (D left)
open HayateRole (Role)
open HayateRolePrefix (Early Late Seen)
open HayateStage (Stage mainBill keyBill)
open HayateStagePrefix (Format)
open HayateNamed (Schema)
open HayateCircuit (Claim Reading)
open HayateCertified (Certificate)
open HayateRebase (Update)
open HayateParcel (Parcel)
open HayatePublication (Policy valid Index)
open HayateHistory (Page read)
open HayateSubmissions (Fields)
open HayatePublicMessages (Contents Decoder sent policy scheme)
open HayateDrawPlan (Draw Entry requests)
open HayateDrawCharges (charges)
open HayateTypedInput (matchesDraw)
open HayateExecution (bill)
open HayateOnce (Proof)
open HayateObserved (Packet)
open HayateArchive (State Book calls table cache ids tapes flagged)
open HayateNative (Batch Fused Prefixed Switching)
open HayateAuthenticated (Main Key)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open WhirMultiProof (Cache Collision)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 25000

section Role

variable {P X Y : Type} {d r g j n k : ℕ} {bs xs ys : List Bool}
    {goal : Claim k → Prop} {v : P → Role r d g j n bs X Y xs ys}
    {h : Reading v goal} {cert : Certificate h}
    {u : Update cert} {a : Early v} {b : Late v}

variable {m : ℕ} {fmt : Format d r bs} (s : Contents fmt) (f : Fields u a b)
    (parse : Decoder s f) (x : s.Source) (p : P) (claim : Claim k) (rdr : Book m)
    (domain : 34 ≤ m) (off : ℕ)

def displayed :=
  let l := tapes rdr domain off (bill v)
  valid (cert := cert) (s.wrap x) p l (cache rdr) claim ∧
    ∀ i : Index v, ∃ z,
      (read (left m (ids rdr domain off (bill v) i))).read (cache rdr) = some z ∧
      parse i z (l.take i.val) = some (sent s f x p (l.take i.val))

theorem checked (width : j+1 ≤ 18) (height : n+1 ≤ 31)
    (ok : displayed s f parse x p claim rdr domain off) :
    HayateInspection.checked (policy s f width height parse) (s.wrap x) p claim rdr domain off := by
  refine ⟨ok.1,?_⟩
  intro i
  obtain ⟨z,h,e⟩ := ok.2 i
  exact ⟨z,h,_,x,rfl,e,rfl⟩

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
    (first : Fields u a b) (second : Fields u' a' b')
    (rot : Decoder (HayatePublicMessages.main prof size small) first)
    (sw : Decoder (HayatePublicMessages.key prof size small) second)
    (pre : Bool) (domain : 34 ≤ m) (out : Packet S P P' prof r k)

def complete (z : State m S) :=
  let value := out z.1
  HayateScheduleCheck.scheduled prof pre k z.2 ∧
  ∃ t, value.2 = some t ∧
    displayed _ first rot (t.main,t.key) t.rotation value.1 z.2 domain 0 ∧
    displayed _ second sw (t.main,t.key) t.switching value.1 z.2 domain (bill v).length

def included (z : State m S) :=
  flagged (bill v) (bill w) z.2 ∨ Collision (cache z.2) ∨
    complete size small first second rot sw pre domain out z

def accept (verify : S → Prop) (z : State m S) :=
  verify z.1 ∧ included size small first second rot sw pre domain out z

theorem covers (jobs : j+1 ≤ 18) (ht : n+1 ≤ 31) (jobs' : j'+1 ≤ 18) (ht' : n'+1 ≤ 31)
    (cost : charges (requests pre k prof) = bill v ++ bill w) (z : State m S)
    (ok : included size small first second rot sw pre domain out z) :
    HayateInspection.included size small
      (policy _ first jobs ht rot) (policy _ second jobs' ht' sw) domain out z := by
  refine ok.imp_right (fun h => h.imp_right ?_)
  rintro ⟨scheduled,t,eq,front,back⟩
  exact ⟨HayateScheduleCheck.count cost scheduled,t,eq,
    checked _ _ _ _ _ _ _ _ _ jobs ht front,
    checked _ _ _ _ _ _ _ _ _ jobs' ht' back⟩

end
end FormalProof4FHE.HasteBoots.HayateDecodedCheck
