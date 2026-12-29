module
public import FormalProof4FHE.HasteBoots.HayateProfileGuard

@[expose] public section
/-!
# Parameter receipts in the command experiment

On a successful run outside the two charged events, every receipt
is an actual oracle call at the concrete tagged input. Both opening
requests are taken from the verifier's own address list.
-/
namespace FormalProof4FHE.HasteBoots.HayateProfileRun

open InputIndexedOracle (World)
open NativeRootMessage (Digest)
open HayateProfileGuard (Confirmed accept checked)
open HayateProfileBytes (app fits distinct)
open HayateDigestLog (asked)
open HayateCommands (Driver Mode verifier)
open HayateCommandRun (begin)
open HayateReference (finish)
open HayateXofReader (Verifier)
open HayateArchive (book)
open InputIndexedOracle (Input)
open HayateParameterBytes (parameters)
open HayateParameterReceipt (Extra)
open HayateProfileHeader (header)
open HayateDigestLog (logged)
open HayateSetupBytes (expected Receipts)
open HayatePayload (parent)
open HayateParentBytes (readMain)
open HayateLocations (Version)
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
set_option maxHeartbeats 2100000
set_option maxRecDepth 23500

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

variable (ver : Version) (pk : Key) (e : ℕ) (wire : S → Input) (z : State m S)

theorem receipts {caller : Digest} (machine : Verifier m S) (world : World) (s : S) (steps : ℕ)
    (eq : z.2 = book machine world s steps) :
    Confirmed small domain out ver pk wire z caller (logged (cache z.2)) v w ↔
    Confirmed small domain out ver pk wire z caller (asked machine world s steps) v w := by
  simp only [Confirmed,eq,HayateParameterReceipt.extra,HayateParameterReceipt.matrices]

variable (driver : Driver S) (world : World) (start : Digest × S) (steps : ℕ)
    (output : Packet (Option (Mode S)) P P' prof r k)
    (setup : Option (Mode S) → Input) (verify : S → Prop)

theorem observed (cost : charges (requests pre k prof) = bill v ++ bill w)
    (rotates : HayateOpeningHeader.From rot (rotation ver k small pk)
      (HayateOpeningHeader.main small))
    (switches : HayateOpeningHeader.From sw (switching ver k small pk)
      (HayateOpeningHeader.key small)) :
    let machine := verifier m driver
    let init := begin app start
    let run := HayateArchive.result machine world init steps
    ¬ flagged (bill v) (bill w) run.2 → ¬ Collision (cache run.2) →
    accept size small rot sw pre domain output ver pk e setup (finish verify) run →
    Confirmed small domain output ver pk setup run start.1 (asked machine world init steps) v w := by
  intro machine init run regular free pass
  have done := pass.1
  dsimp only [run] at done
  rw [HayateArchive.value] at done
  have order : Ordered run.2 :=
    HayateBookOrder.commands driver app fits distinct world start steps verify done free
  have origin : HayateBookOrigin.Started run.2 start.1 :=
    HayateBookOrigin.commanded driver world start steps verify done free
  exact (receipts (v := v) (w := w) small domain output ver pk setup run
    machine world init steps rfl).mp
      (checked size small rot sw pre domain output ver pk e setup run cost rotates switches origin order regular free pass.2)

end
end FormalProof4FHE.HasteBoots.HayateProfileRun
