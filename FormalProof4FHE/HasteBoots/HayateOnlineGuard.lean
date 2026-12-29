module
public import FormalProof4FHE.HasteBoots.HayateOnline

@[expose] public section
/-!
# Online inspection using the stored public-key setup

The public key is checked on the original claim. The online test
reads the two statement pages and sampled openings. The comparison
of the setup uses the value retained by the first phase. The
previous inspection, including all public columns and the parameter
receipts, follows on every regular accepted run.
-/
namespace FormalProof4FHE.HasteBoots.HayateOnlineGuard

open InputIndexedOracle (Input World)
open HayateParameterBytes (parameters)
open HayateParameterReceipt (Extra)
open HayateProfileHeader (header)
open HayateDigestLog (logged)
open HayateSetupBytes (expected Receipts)
open HayatePayload (parent)
open HayateParentBytes (readMain)
open HayateLocations (Version count)
open HayateHashProgram (Loaded)
open HayatePreprocess (Setup prepare program)
open HayatePublicClaim (normal)
open HayateOnline (online Compared)
open HayateStatementWords (Key)
open HayateStatementReader (rotation switching)
open HayateStatementTransfer (packet)
open HayateOpeningPage (reached previous)
open HayateStatementPair (Shared shared)
open HayateParameterLog (Parameters)
open HayateDrawPlan (requests)
open HayateDrawCharges (charges)
open HayateLeafPages (Equations)
open HayateLeafCheck (complete included)
open HayateBookOrder (Ordered pages)
open HayateOpeningIndex (beginAt bound)
open HayateArchive (calls)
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
set_option maxHeartbeats 580000
set_option maxRecDepth 23500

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
    (pre : Bool) (domain : 34 ≤ m) (out : Packet S P P' prof (count ver k) k)

variable (pk : Key) (e : ℕ) (wire : S → Input) (z : State m S)

local notation "mainRule" =>
  rot.restrict (HayateLoggedReader.main small (parameters prof) e (rotation ver k small pk))
local notation "keyRule" =>
  sw.restrict (HayateLoggedReader.key small ver (parameters prof) e (switching ver k small pk))

def ready (setup : Setup) :=
  let value := out z.1
  let claim := normal ver value.1
  HayateScheduleCheck.scheduled prof pre k z.2 ∧ value.1.statement.key = pk ∧
  ∃ t p x, value.2 = some t ∧
    reached v z.2 domain 0 p ∧
    readMain ver k small (parent p) = some x ∧
    header prof setup.1.profile <+: parent p ∧
    Compared ver setup t x ∧
    online HayateLookupRequests.main true mainRule (t.main,t.key) t.rotation claim z.2 domain 0 ∧
    online HayateLookupRequests.key false keyRule (t.main,t.key) t.switching claim z.2 domain
      (bill v).length

def inspect (seen : S → Option Setup) :=
  flagged (bill v) (bill w) z.2 ∨ Collision (cache z.2) ∨
    ∃ a, seen z.1 = some a ∧ ready ver size small rot sw pre domain out pk e z a

variable (blind : rot.pub = HayatePackedCertificates.blind ver)
    (keys : sw.pub = HayatePackedCertificates.key ver)
include blind keys

theorem regular (world : World) (free : ¬ Collision (cache z.2))
    (load : Loaded world (program prof pk) (logged (cache z.2)))
    (wireEq : wire z.1 = (prepare prof pk world).1.public (prepare prof pk world).2)
    (ok : ready ver size small rot sw pre domain out pk e z (prepare prof pk world)) :
    complete size small mainRule keyRule pre domain (packet ver out) z ∧
      HayateProfileGuard.support small domain out ver wire z v := by
  obtain ⟨sched,keyEq,t,p,x,et,hp,hx,hh,same,one,two⟩ := ok
  have extra := HayateOnline.extra ver pk t x world (cache z.2) load same
  have matchKey : (normal ver (out z.1).1).statement.key = pk := keyEq
  have a₁ := one.2.1
  have a₂ := two.2.1
  dsimp only [HayatePublicMessages.main,HayateParcel.main,HayateCommitted.main] at a₁
  dsimp only [HayatePublicMessages.key,HayateParcel.key,HayateCommitted.key] at a₂
  have certs := HayateKeyMatch.both ver pk t.main t.key world (cache z.2) free load
    same.keys small a₁ a₂
  constructor
  · refine ⟨sched,t,et,?_,?_⟩
    · refine (HayateOnline.split HayateLookupRequests.main true mainRule (t.main,t.key)
        t.rotation (normal ver (out z.1).1) z.2 domain 0).mpr ⟨one,?_⟩
      dsimp only [HayatePublicMessages.main,HayateParcel.main,HayateClaimBinding.Binding.restrict]
      rw [blind,HayatePackedCertificates.blind,matchKey]
      exact certs.1
    refine (HayateOnline.split HayateLookupRequests.key false keyRule (t.main,t.key)
      t.switching (normal ver (out z.1).1) z.2 domain (bill v).length).mpr ⟨two,?_⟩
    dsimp only [HayatePublicMessages.key,HayateParcel.key,HayateClaimBinding.Binding.restrict]
    rw [keys,HayatePackedCertificates.key,matchKey]
    exact certs.2
  refine ⟨t,p,(prepare prof pk world).1.profile,x,et,hp,hx,hh,?_,extra⟩
  rw [same.publicData]
  exact wireEq

theorem checked (world : World) (seen : S → Option Setup)
    (got : seen z.1 = some (prepare prof pk world))
    (wireEq : ∀ a, seen z.1 = some a → wire z.1 = a.1.public a.2)
    (load : Loaded world (program prof pk) (logged (cache z.2)))
    (ok : inspect ver size small rot sw pre domain out pk e z seen) :
    HayateProfileGuard.inspect size small rot sw pre domain out ver pk e wire z := by
  by_cases free : Collision (cache z.2)
  · exact Or.inr (Or.inl free)
  rcases ok with stop|coll|⟨a,h,ready⟩
  · exact Or.inl stop
  · contradiction
  obtain rfl := Option.some.inj (h.symm.trans got)
  exact Or.inr (Or.inr (regular ver size small rot sw pre domain out pk e wire z blind keys
    world free load (wireEq _ got) ready))

end
end FormalProof4FHE.HasteBoots.HayateOnlineGuard
