module
public import FormalProof4FHE.HasteBoots.HayateOnlineGuard
public import FormalProof4FHE.HasteBoots.HayateCheckedPaths

@[expose] public section
/-!
# Security after public-key preprocessing

The initialization, including both trees of public key data, is
part of the verifier's time and oracle budget. The online test
uses stored commitments and verifies the supplied openings.
-/
namespace FormalProof4FHE.HasteBoots.HayateOnlineResult

open InputIndexedOracle (Input World)
open NativeRootMessage (Digest)
open HayateLocations (Version count)
open HayateStatementWords (Key)
open HayateStatementReader (rotation switching)
open HayateParameterBytes (parameters)
open HayateStatementTransfer (packet)
open HayateProfileBytes (app)
open HayatePublicClaim (normal)
open HayateDrawPlan (requests)
open HayateDrawCharges (charges)
open HayateArchive (cache flagged)
open HayateStage (mainBill keyBill)
open HayateObserved (Packet)
open HayateClaimBinding (Binding)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open WhirMultiProof (Collision)
open HayateRole (Role)
open HayateRolePrefix (Early Late)
open HayateCircuit (Claim Reading)
open HayateCertified (Certificate)
open HayateRebase (Update)
open HayateSubmissions (Fields)
open HayateExecution (bill)
open HayateFullEvents (Holds)
open HayateFull (Integrity probability)
open HayateRemoveInspection (gap)
open HayateClean (Work)
open HayateByteDomain (D X)
open HayateLong (Circuit)
open HayateCommands (Driver Mode verifier)
open HayateCommandRun (setup)
open HayateCommandSecurity (output)
open HayateReference (machine start claim finish)
open HayateProfileGuard (Confirmed)
open HayateProfileResult (trusted report)
open HayatePreprocess (Setup cost)
open HayatePreprocessed (State driver actual wire load)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2450000
set_option maxRecDepth 25500

variable {m k : ℕ} (ver : Version) {S P P' : Type} {prof : Protocol16BlowupProfile}
variable {X Y X' Y' : Type} {g n g' n' : ℕ} {xs ys xs' ys' : List Bool}
    {v : P → Role (count ver k) 18 g 17 n (mainBill (count ver k)) X Y xs ys}
    {w : P' → Role (26*k+13) 11 g' 12 n' keyBill X' Y' xs' ys'}
    {main : Reading v (@Claim.main k)} {key : Reading w (@Claim.key k)}
    {cert : Certificate main} {cert' : Certificate key}
    {u : Update cert} {u' : Update cert'}
    {a : Early v} {b : Late v} {a' : Early w} {b' : Late w}
    (size : (count ver k) ≤ 138*1024+192) (small : k ≤ 1024)
    {first : Fields u a b} {second : Fields u' a' b'}
    (rot : Binding (HayatePublicMessages.main prof size small) first)
    (sw : Binding (HayatePublicMessages.key prof size small) second)

    (pre : Bool) (domain : 34 ≤ m)
    (pk : Key) (e : ℕ) (fallback : Claim k)
    (out : Packet (State S) P P' prof (count ver k) k)

def check (z : HayateArchive.State m (Option (Mode (State S)))) :=
  HayateOnlineGuard.inspect ver size small rot sw pre domain (output fallback out) pk e
    z HayatePreprocessed.read

variable {B : Type} [Fintype B] [DecidableEq B] {l : ℕ}
    (d : Setup → Driver S) (p : Circuit m l B) (steps q : ℕ)
    (init : Work (D m) (HayateByteDomain.X m) B → Digest × S) (verify : State S → Prop)

local notation "tested" => check ver size small rot sw pre domain pk e fallback out
local notation "base" => HayateProfileResult.check size small rot sw pre domain ver pk e wire fallback out
local notation "pass" => (fun z : HayateArchive.State m (Option (Mode (State S))) =>
  finish verify (Prod.fst z))
local notation "drv" => driver prof d
local notation "budget" => (cost prof + steps)
local notation "initial" => HayatePreprocessed.init prof pk init

structure Guarantee : Prop where
  inspected : Integrity (machine drv) budget p q (start app initial)
    (fun z => pass z ∧ tested z) (claim fallback out)
  evidence : ∀ (world : World) (input : Digest × S),
    let z := actual prof pk d m world input steps
    ¬ flagged (bill v) (bill w) z.2 → ¬ Collision (cache z.2) → pass z → tested z →
    Confirmed small domain (output fallback out) ver pk (trusted wire) z input.1
      (HayateDigestLog.asked (verifier m drv) world (HayateCommandRun.begin app (load prof pk input))
        budget) v w
  ordinary : Holds (machine drv) budget (start app initial) pass tested →
    Integrity (verifier m drv) budget p q (setup app initial) (finish verify) (report fallback out)
  pq128 : gap (verifier m drv) budget p q (setup app initial) (finish verify) tested ≤ 7/2^131 →
    probability (verifier m drv) budget p q (setup app initial) (finish verify)
      (report fallback out) HayateSecurity.fails ≤ 1/2^128 ∧
    probability (verifier m drv) budget p q (setup app initial) (finish verify)
      (report fallback out) (fun c => HayateExtractor.recover c = none) ≤ 1/2^128

variable (blind : rot.pub = HayatePackedCertificates.blind ver)
    (keys : sw.pub = HayatePackedCertificates.key ver) (limit : 1830 ≤ m)
include blind keys limit

theorem checked (world : World) (input : Digest × S) :
    let z := actual prof pk d m world input steps
    pass z → tested z → base z := by
  intro z ok test
  exact HayateOnlineGuard.checked ver size small rot sw pre domain (output fallback out) pk e
    (trusted wire) z blind keys world HayatePreprocessed.read
    (HayatePreprocessed.snapshot prof pk d m world input steps limit verify ok)
    (fun _ => HayatePreprocessed.supplied)
    (HayatePreprocessed.loaded prof pk d m world input steps limit) test

theorem prove (h : HayateProfileResult.Guarantee size small rot sw pre domain ver pk e wire
    fallback out drv p budget q initial verify) :
    Guarantee ver size small rot sw pre domain pk e fallback out d p steps q init verify := by
  have cover : Holds (machine drv) budget (start app initial) pass (fun z => tested z → base z) :=
    fun y u => checked ver size small rot sw pre domain pk e fallback out d steps verify
      blind keys limit y (init u)
  have bound := HayateCheckedPaths.transfer (machine drv) budget p q (start app initial) pass
    (HayateReference.recorded drv app budget initial verify) (claim fallback out) tested base
    cover h.inspected
  have read := HayateReference.reads drv app budget initial verify
  refine ⟨bound,?_,HayateRemoveInspection.transfer _ _ _ _ _ _ read tested (report fallback out) bound,
    HayateRemoveInspection.pq128 _ _ _ _ _ _ read tested (report fallback out) bound⟩
  intro world input z regular free ok test
  exact h.evidence world (load prof pk input) regular free ok
    (checked ver size small rot sw pre domain pk e fallback out d steps verify
      blind keys limit world input ok test)

end
end FormalProof4FHE.HasteBoots.HayateOnlineResult
