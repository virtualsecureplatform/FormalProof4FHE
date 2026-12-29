module
public import FormalProof4FHE.HasteBoots.HayatePublication

@[expose] public section
/-!
# Local compact verification on the actual replies

An execution either passes the packet checks or incurs one
of the charged events. The latter disjunction is for the
security bound. A verifier can reject on any additional rule.
-/
namespace FormalProof4FHE.HasteBoots.HayateInspection

open InputIndexedOracle (Input World)
open HayateByteDomain (D left)
open HayateXofReader (Verifier run old)
open HayateRole (Role)
open HayateRolePrefix (Seen)
open HayateStage (mainBill keyBill)
open HayateStagePrefix (Format)
open HayateCircuit (Claim Reading)
open HayateCertified (Certificate)
open HayateExecution (bill)
open HayateNamed (Schema)
open HayateParcel (Parcel)
open HayatePublication (Policy posted valid)
open HayateOnce (Proof)
open HayateObserved (Packet)
open HayateClean (Work)
open HayateCalls (names tape)
open HayateArchive (State Book calls table cache ids tapes flagged capture boot book)
open WhirMultiProof (Collision)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500

section Role
variable {S G P X Y : Type} {m d r g j n k : ℕ} {bs xs ys : List Bool}
    {goal : Claim k → Prop} {v : P → Role r d g j n bs X Y xs ys}
    {h : Reading v goal} {cert : Certificate h} {u : Seen v} {fmt : Format d r bs}
    {s : Schema cert u fmt}
    (policy : Policy s) (t : Parcel fmt) (p : P) (claim : Claim k) (rdr : Book m)
    (domain : 34 ≤ m) (off : ℕ)

def checked :=
  let l := tapes rdr domain off (bill v)
  valid (cert := cert) t p l (cache rdr) claim ∧
    posted policy t p l (cache rdr) (left m ∘ ids rdr domain off (bill v))

theorem read (q : Verifier m S) (w : World) (z : S) (steps : ℕ)
    (fits : off+(bill v).length ≤ (calls (book q w z steps)).length)
    (ok : checked policy t p claim (book q w z steps) domain off) :
    let u := HayateArchive.result q w z steps
    let xs := names domain off (bill v) (u,tape (capture q) w (z,[]) steps)
    let l := List.ofFn (HayateRetries.raw w ∘ xs)
    let db := old (capture q) w (z,[]) steps
    valid (cert := cert) t p l db claim ∧ posted policy t p l db (left m ∘ xs) := by
  have eq := funext (HayateArchive.address q w z steps domain off (bill v))
  unfold checked at ok
  rw [HayateArchive.correct _ _ _ _ _ _ _ fits,HayateArchive.log,eq] at ok
  exact ok

end Role

variable {m k r : ℕ} {S P P' : Type} {prof : Protocol16BlowupProfile}
variable {X Y X' Y' : Type} {g j n g' j' n' : ℕ} {xs ys xs' ys' : List Bool}
    {v : P → Role r 18 g j n (mainBill r) X Y xs ys}
    {w : P' → Role (26*k+13) 11 g' j' n' keyBill X' Y' xs' ys'}
    {main : Reading v (@Claim.main k)} {key : Reading w (@Claim.key k)}
    {cert : Certificate main} {cert' : Certificate key}
    {u : Seen v} {u' : Seen w}
    (size : r ≤ 138*1024+192) (small : k ≤ 1024)
    {rot : Schema cert u (HayateStagePrefix.main prof r)}
    {sw : Schema cert' u' (HayateStagePrefix.key prof small)}
    (first : Policy rot) (second : Policy sw)
    (domain : 34 ≤ m) (out : Packet S P P' prof r k)
    {B : Type}
    (verifier : Verifier m S) (steps : ℕ)
    (init : Work (D m) (HayateByteDomain.X m) B → S) (verify : S → Prop)

def packet (z : State m S) (t : Proof P P' prof r k) :=
  let c := (out z.1).1
  checked first (HayateParcel.main t.main t.key size small) t.rotation c z.2 domain 0 ∧
  checked second (HayateParcel.key t.main t.key size small) t.switching c z.2 domain
    (bill v).length

def complete (z : State m S) :=
  (calls z.2).length = (bill v).length + (bill w).length ∧
  ∃ t, (out z.1).2 = some t ∧ packet size small first second domain out z t

def included (z : State m S) :=
  flagged (bill v) (bill w) z.2 ∨ Collision (cache z.2) ∨
    complete size small first second domain out z

def accept (z : State m S) :=
  verify z.1 ∧ included size small first second domain out z

def report (z : State m S) := out z.1

abbrev TestCase := HayateActual.Case (bill v) (bill w) (capture verifier) steps (boot init)
  (accept size small first second domain out verify)

variable (t : TestCase size small first second domain out verifier steps init verify)

theorem ordinary :
    complete size small first second domain out
      (HayateArchive.result verifier t.world (init t.z) steps) := by
  obtain ⟨_,f|c|ok⟩ := t.pass
  · exact False.elim <| t.safe (HayateArchive.fault _ _ _ _ _ _ f)
  · exact False.elim <| t.free (HayateArchive.log verifier t.world (init t.z) steps ▸
      (show Collision (cache (book verifier t.world (init t.z) steps)) from c))
  exact ok

theorem decoded :
    HayateActual.Decoded (bill v) (bill w) (capture verifier) steps (boot init)
      (accept size small first second domain out verify) (report out) := by
  intro y
  obtain ⟨_,t',eq,_⟩ := ordinary size small first second domain out verifier steps init verify y
  exact ⟨t',eq⟩

end
end FormalProof4FHE.HasteBoots.HayateInspection
