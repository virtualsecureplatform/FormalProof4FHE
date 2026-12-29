module
public import FormalProof4FHE.HasteBoots.HayateRustBreach
public import FormalProof4FHE.HasteBoots.HayateRustChoice

@[expose] public section
/-!
# Branch evidence for the public setup and verification experiment
-/
namespace FormalProof4FHE.HasteBoots.HayateRustAlarm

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
open HayateCommands (Driver Mode)
open HayateCommandSecurity (output)
open HayateReference (claim finish)
open HayateArchive (capture boot)
open HayatePublicStart (verifier start run)
open HayateOnlineResult (check)
open HayateLeafCheck (Sufficient)
open HayatePublicMessages (policy scheme)
open HayateProfileGuard (Confirmed)
open HayateProfileResult (trusted report)
open HayatePreprocess (Setup cost)
open HayatePreprocessed (State driver actual wire load)
open HayateOnlineGrowth (Keeps)
open HayatePublicResult (Guarantee)
open HayateSuffixCapture (record trim)
open HayateRustEnvelope (Event Bounded permit)
open HayateRustInspection (Inspected Passed)
open HayateRustPairing (prefixMode)
open HayateSecurity (fails)
open HayateRustBreach (failure issued sameCharge Resolves)
open HayateRustSelector (Detector)
open HayateRustFixedCalls (Labels Source)
open HayateHalting (Fits)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {m k : ℕ} {S B J : Type} {prof : Protocol16BlowupProfile}
    (tag : Detector (D m) J) (idx : J)
    {ver : Version} {pk : Key} {e g h : ℕ} {domain : 34 ≤ m}
def Guard (prof : Protocol16BlowupProfile) (ver : Version) (k : ℕ) (book : HayateArchive.Book m) :=
  let ds := charges (requests (prefixMode ver) k prof)
  flagged ds [] book ∨ Collision (cache book) ∨
    Labels tag idx (cache book) (HayateArchive.calls book) ds.length

def alarm (domain : 34 ≤ m) (prof : Protocol16BlowupProfile) (pk : Key)
    (ver : Version) (k e g h calls : ℕ)
    (d : Setup → Driver S) (steps : ℕ) (init : Work (D m) (X m) B → S) : Event m B :=
  fun world input =>
    failure domain prof pk ver k e g h calls d steps init world input ∧
    Guard tag idx prof ver k (trim (cost prof) (run m prof pk d world (init input) steps)).2

abbrev Permitted (prof : Protocol16BlowupProfile) (pk : Key) (d : Setup → Driver S)
    (steps : ℕ) (init : Work (D m) (X m) B → S) (calls : ℕ) (test : Event m B) :=
  Source tag idx (capture (capture (verifier m prof d))) (cost prof + steps)
    (boot (boot (start prof pk ∘ init))) calls test

variable (ver : Version) {P P' : Type}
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
    (domain : 34 ≤ m)
    (pk : Key) (e : ℕ)

local notation "mainRule" =>
  rot.restrict (HayateLoggedReader.main small (parameters prof) e (rotation ver k small pk))
local notation "keyRule" =>
  sw.restrict (HayateLoggedReader.key small ver (parameters prof) e (switching ver k small pk))

variable (blind : rot.pub = HayatePackedCertificates.blind ver)
    (keys : sw.pub = HayatePackedCertificates.key ver) (limit : 1830 ≤ m)

variable [Fintype B] [DecidableEq B] (d : Setup → Driver S)
    (steps : ℕ) (init : Work (D m) (HayateByteDomain.X m) B → S)
local notation "drv" => verifier m prof d
local notation "budget" => cost prof + steps
local notation "initial" => start prof pk ∘ init
local notation "verify" => (fun _ : State S => True)
local notation "pre" => prefixMode ver

include blind keys limit

theorem permitted (calls gval hval : ℕ) (resolve : Resolves ver size small rot sw domain pk e gval hval)
    (grow : Keeps rot) (more : Keeps sw) (height : n+1 ≤ 31) (height' : n'+1 ≤ 31)
    (plan : charges (requests pre k prof) = bill v ++ bill w)
    (front : Sufficient HayateLookupRequests.main true mainRule)
    (back : Sufficient HayateLookupRequests.key false keyRule)
    (caps : calls ≤ 2^40) (mainFits : Fits (bill v)) (keyFits : Fits (bill w)) :
    Permitted tag idx prof pk d steps init calls
      (alarm tag idx domain prof pk ver k e gval hval calls d steps init) := by
  have read := HayatePublicStart.reads m prof pk d steps init verify
  have linked := HayatePublicStart.linked m prof pk d steps limit init verify
  have full := HayateRustChoice.secure tag idx size small
    (policy (HayatePublicMessages.main prof size small) first (by decide) height (mainRule).parse)
    (policy (HayatePublicMessages.key prof size small) second (by decide) height' (keyRule).parse)
    domain drv budget initial (finish verify) calls caps mainFits keyFits read linked
  apply full.mono
  rintro world input ⟨⟨pass,setup,loaded,problem⟩,guard⟩
  let z := run m prof pk d world (init input) steps
  obtain ⟨fallback,out,bad,cover⟩ := issued ver size small rot sw domain pk e gval hval
    resolve plan (trim (cost prof) z) setup pass.1 loaded problem
  have test := HayateProofOnly.includeExceptions ver size small rot sw pre domain pk e
    fallback out d steps grow more limit world (init input) cover
  have incl := HayatePublicPaths.cover ver size small rot sw pre domain pk e fallback out
    d steps init verify blind keys limit height height' plan front back world input pass.1 test
  refine ⟨pass,?_⟩
  have part := HayateProofBook.suffix prof pk d world (init input) limit steps
  have transferred := HayateProofOnly.exceptions part (bill v) (bill w)
  by_cases collision : Collision (cache z.2)
  · exact ⟨fun _ => ((packet ver (output fallback out) z.1).1,none),bad,
      .inr (.inl collision),fun h => (h rfl).elim⟩
  rcases guard with flagged | hit | good
  · have early := transferred.1.mp ((sameCharge (by rw [plan]; simp)).mp flagged)
    exact ⟨fun _ => ((packet ver (output fallback out) z.1).1,none),bad,
      .inl early,fun h => (h rfl).elim⟩
  · exact (collision (transferred.2 hit)).elim
  refine ⟨packet ver (output fallback out),bad,incl,fun _ => ?_⟩
  rw [plan,List.length_append] at good
  refine ⟨good.1.trans_eq (congrArg List.length part.names),?_⟩
  intro x mem
  exact (tag x).keeps part.hashes collision (good.2 x (part.names.symm ▸ mem))
end
end FormalProof4FHE.HasteBoots.HayateRustAlarm
