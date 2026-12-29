module
public import FormalProof4FHE.HasteBoots.HayateConcrete
public import FormalProof4FHE.HasteBoots.HayateRustInspection
public import FormalProof4FHE.HasteBoots.HayateRustEnvelope
public import FormalProof4FHE.HasteBoots.HayateProofOnly

@[expose] public section
/-!
# From a recorded source inspection to a fixed-output soundness event

A failing claim is charged even when a retry or a hash collision
prevents reconstruction. On ordinary runs the online checks use the
post-setup book. The public-path theorem restores full chronology.
-/
namespace FormalProof4FHE.HasteBoots.HayateRustBreach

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
open scoped Classical
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 28000

variable {m k l : ℕ} {S B : Type} {prof : Protocol16BlowupProfile}
    {ver : Version} {pk : Key} {e g h : ℕ} {domain : 34 ≤ m}

/-- Only proof-phase pages occur in this predicate. The budget on the whole
    verifier, including setup, is imposed in `failure` below. -/
def Evidence (domain : 34 ≤ m) (prof : Protocol16BlowupProfile) (pk : Key)
    (ver : Version) (k e g h : ℕ) (book : HayateArchive.Book m) (setup : Setup) :=
  ∃ c : Claim k, fails c ∧
    (flagged (charges (requests (prefixMode ver) k prof)) [] book ∨
     Collision (cache book) ∨
     ∃ t t', Inspected domain book g h prof pk setup ver k e c t t')

def failure (domain : 34 ≤ m) (prof : Protocol16BlowupProfile) (pk : Key)
    (ver : Version) (k e g h calls : ℕ)
    (d : Setup → Driver S) (steps : ℕ) (init : Work (D m) (X m) B → S) :
    Event m B := fun world input =>
  let z := run m prof pk d world (init input) steps
  permit (finish fun _ => True) calls z ∧
  ∃ setup, HayatePreprocessed.read z.1 = some setup ∧
    Evidence domain prof pk ver k e g h (trim (cost prof) z).2 setup

theorem sameCharge {a b c d : List Bool} {book : HayateArchive.Book m}
    (equal : a.length + b.length = c.length + d.length) :
    flagged a b book ↔ flagged c d book := by
  simp only [flagged,HayateRetries.Early,equal]

theorem nonneg (q calls : ℕ) : 0 ≤ HayateConcrete.error q calls := by
  unfold HayateConcrete.error HayateQueryCosts.combined HayateQueryCosts.role
    HayateQueryCosts.mult HayateQueryCosts.cap HayateQueryCosts.stop HayateConsistency.overhead
  positivity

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

def Resolves (g h : ℕ) :=
  ∀ {book setup c t t'}, Inspected domain book g h prof pk setup ver k e c t t' →
    ∃ x y, Passed rot sw domain book pk e setup c t t' x y

theorem issued (g h : ℕ) (resolve : Resolves ver size small rot sw domain pk e g h)
    (plan : charges (requests (prefixMode ver) k prof) = bill v ++ bill w)
    (z : HayateArchive.State m (Option (Mode (State S)))) (setup : Setup)
    (pass : finish (fun _ => True) z.1) (read : HayatePreprocessed.read z.1 = some setup)
    (ev : Evidence domain prof pk ver k e g h z.2 setup) :
    ∃ (fallback : Claim k) (out : Packet (State S) P P' prof (count ver k) k),
      fails (packet ver (output fallback out) z.1).1 ∧
      HayateProofOnly.covered ver size small rot sw (prefixMode ver) domain pk e fallback out z := by
  obtain ⟨c,bad,exception | collision | ⟨t,t',ok⟩⟩ := ev
  · refine ⟨c,fun _ => (c,none),?_,.inl ((sameCharge (by rw [plan];simp)).mp exception)⟩
    cases eq : z.1 with
    | none => exact (HayatePublicClaim.failure ver c).mpr bad
    | some x => cases x <;> exact (HayatePublicClaim.failure ver c).mpr bad
  · refine ⟨c,fun _ => (c,none),?_,.inr (.inl collision)⟩
    cases eq : z.1 with
    | none => exact (HayatePublicClaim.failure ver c).mpr bad
    | some x => cases x <;> exact (HayatePublicClaim.failure ver c).mpr bad
  obtain ⟨x,y,present⟩ := resolve ok
  let out : Packet (State S) P P' prof (count ver k) k := fun _ => (c,some ⟨t,t',x,y⟩)
  have value : output c out z.1 = (c,some ⟨t,t',x,y⟩) := by
    cases eq : z.1 with
    | none => simp [eq,finish] at pass
    | some state => cases state <;> simp [eq,finish] at pass; rfl
  refine ⟨c,out,?_,.inr (.inr ⟨setup,read,present _ _ value⟩)⟩
  rw [packet,value]
  exact (HayatePublicClaim.failure ver c).mpr bad

local notation "mainRule" =>
  rot.restrict (HayateLoggedReader.main small (parameters prof) e (rotation ver k small pk))
local notation "keyRule" =>
  sw.restrict (HayateLoggedReader.key small ver (parameters prof) e (switching ver k small pk))

variable (blind : rot.pub = HayatePackedCertificates.blind ver)
    (keys : sw.pub = HayatePackedCertificates.key ver) (limit : 1830 ≤ m)

variable [Fintype B] [DecidableEq B] (d : Setup → Driver S) (p : Circuit m l B)
    (steps q : ℕ) (init : Work (D m) (HayateByteDomain.X m) B → S)
local notation "drv" => verifier m prof d
local notation "budget" => cost prof + steps
local notation "initial" => start prof pk ∘ init
local notation "verify" => (fun _ : State S => True)
local notation "pre" => prefixMode ver

include blind keys limit

theorem bound (calls gval hval : ℕ) (resolve : Resolves ver size small rot sw domain pk e gval hval)
    (grow : Keeps rot) (more : Keeps sw) (height : n+1 ≤ 31) (height' : n'+1 ≤ 31)
    (plan : charges (requests pre k prof) = bill v ++ bill w)
    (front : Sufficient HayateLookupRequests.main true mainRule)
    (back : Sufficient HayateLookupRequests.key false keyRule)
    (sound : ∀ (out : Packet (HayateArchive.State m (HayateArchive.State m
        (Option (Mode (State S))))) P P' prof (count ver k) k) accept,
      HayateQueryEvents.Within (capture (capture drv)) budget calls (boot (boot initial)) accept →
      HayateConformance.Conforms size small
        (scheme u a b (HayateStagePrefix.main prof (count ver k)) (by decide) height)
        (scheme u' a' b' (HayateStagePrefix.key prof small) (by decide) height')
        domain out (capture (capture drv)) budget (boot (boot initial)) accept →
      HayateFull.probability (capture (capture drv)) budget p q (boot (boot initial)) accept
        (fun z => (out z).1) fails ≤ HayateConcrete.error q calls) :
    Bounded p q (HayateConcrete.error q calls) (failure domain prof pk ver k e gval hval calls d steps init) := by
  have read := HayatePublicStart.reads m prof pk d steps init verify
  have linked := HayatePublicStart.linked m prof pk d steps limit init verify
  have full := HayateRustEnvelope.secure size small
    (policy (HayatePublicMessages.main prof size small) first (by decide) height (mainRule).parse)
    (policy (HayatePublicMessages.key prof size small) second (by decide) height' (keyRule).parse)
    domain drv budget initial (finish verify) calls (nonneg _ _) read linked sound
  apply full.mono
  rintro world input ⟨pass,setup,loaded,problem⟩
  let z := run m prof pk d world (init input) steps
  obtain ⟨fallback,out,bad,cover⟩ := issued ver size small rot sw domain pk e gval hval
    resolve plan (trim (cost prof) z) setup pass.1 loaded problem
  have test := HayateProofOnly.includeExceptions ver size small rot sw pre domain pk e
    fallback out d steps grow more limit world (init input) cover
  have incl := HayatePublicPaths.cover ver size small rot sw pre domain pk e fallback out
    d steps init verify blind keys limit height height' plan front back world input pass.1 test
  exact ⟨pass,packet ver (output fallback out),bad,incl⟩

end
end FormalProof4FHE.HasteBoots.HayateRustBreach
