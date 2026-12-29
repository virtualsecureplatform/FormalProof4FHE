module
public import FormalProof4FHE.HasteBoots.HayateFull

@[expose] public section
/-!
# PQ128 for a prover and verifier sharing a streaming byte oracle

The verifier receives whole ideal streams, even for field
requests. Each acceptance and its claim must have a finite
witness. The quantum prover has any finite answer width.
Only the query and verifier step counts enter the bound.
-/
namespace FormalProof4FHE.HasteBoots.HayateFullSecurity

open InputIndexedOracle (World)
open HayateByteDomain (D X)
open HayateByteCalls (tapes)
open HayateXofReader (Verifier run old short combine)
open HayateRole (Role)
open HayateRolePrefix (Seen)
open HayateStage (mainBill keyBill)
open HayateCircuit (Claim Reading)
open HayateCertified (Certificate)
open HayateExecution (bill)
open HayateNamed (Schema)
open HayateRoleHistory (Names)
open HayateObserved (Packet)
open HayateTranscriptCheck (Collection uniform accepted)
open HayateLong (Circuit)
open HayateClean (Work)
open HayateFull (Integrity)
open HayateNative (Batch Fused Prefixed Switching)
open HayateSchemas (fused prefixed switching single16 single17 singleKey)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500

section

variable {m k r : ℕ} {S G P P' : Type} {prof : Protocol16BlowupProfile}
variable {X Y X' Y' : Type} {g j n g' j' n' : ℕ} {xs ys xs' ys' : List Bool}
    {v : P → Role r 18 g j n (mainBill r) X Y xs ys}
    {w : P' → Role (26*k+13) 11 g' j' n' keyBill X' Y' xs' ys'}
    {main : Reading v (@Claim.main k)} {key : Reading w (@Claim.key k)}
    {cert : Certificate main} {cert' : Certificate key}
    {u : Seen v} {u' : Seen w}
    (size : r ≤ 138*1024+192) (small : k ≤ 1024)
    (rot : Schema cert u (HayateStagePrefix.main prof r))
    (sw : Schema cert' u' (HayateStagePrefix.key prof small))
    (a : Names m S (bill v)) (b : Names m S (bill w))
    (c : Collection m S G P P' prof r k)

    (out : Packet S P P' prof r k)
    {B : Type}
    (verifier : Verifier m S) (steps : ℕ)
    (init : Work (D m) (HayateByteDomain.X m) B → S) (verify : S → Prop)

def Refines :=
  HayateFiniteRead.Finishes verifier steps init verify (fun s => (out s).1) ∧
  uniform size small rot sw a b c ∧
  ∀ (world : World) z, let s := run verifier world (init z) steps
    verify s → accepted (cert := cert) (cert' := cert') size small a b c out
      (HayateJournal.tape (tapes m world)) s (old verifier world (init z) steps)

theorem fixed (ok : Refines size small rot sw a b c out verifier steps init verify) (y : World)
    [Fintype B] [DecidableEq B] :
    HayateRefinement.Refines size small rot sw a b c out (short verifier y) steps init verify := by
  refine ⟨ok.2.1,?_⟩
  intro world z
  have h := ok.2.2 (combine m y world) z
  rw [HayateXofReader.tapes] at h
  rw [HayateXofReader.same,HayateXofReader.log]
  exact h

end

variable {n g h l : ℕ} {S G B : Type} [Fintype B] [DecidableEq B]
    (v : Verifier n S) (p : Circuit n l B) (steps q : ℕ)
    (init : Work (D n) (X n) B → S) (verify : S → Prop)

variable (domain : 34 ≤ n) (hq : q ≤ 2^64) (cap : steps ≤ 2^40)
    (prof : Protocol16BlowupProfile)
include domain hq cap

theorem protocol16 (u : Batch)
    (a : Names n S (HayateSchedule.fused u.gates u.bits u.rows16))
    (b : Names n S (HayateSchedule.switching u.gates u.bits))
    (c : Collection n S G (Fused u g) (Switching u h) prof u.rows16 u.gates)
    (out : Packet S (Fused u g) (Switching u h) prof u.rows16 u.gates)
    (ok : Refines u.limits.2.1 u.size (fused prof u) (switching prof u)
      a b c out v steps init verify) :
    Integrity v steps p q init verify (fun s => (out s).1) :=
  HayateFull.transfer _ _ _ _ _ _ _ ok.1 fun y c' =>
    HayateByteSecurity.protocol16 _ c' steps q init verify domain hq cap prof u
      a b c out (fixed _ _ _ _ _ _ _ _ _ _ _ _ ok y)

theorem protocol17 (u : Batch)
    (a : Names n S (HayateSchedule.prefixed u.bits u.rows17))
    (b : Names n S (HayateSchedule.switching u.gates u.bits))
    (c : Collection n S G (Prefixed u g) (Switching u h) prof u.rows17 u.gates)
    (out : Packet S (Prefixed u g) (Switching u h) prof u.rows17 u.gates)
    (ok : Refines u.limits.2.2 u.size (prefixed prof u) (switching prof u)
      a b c out v steps init verify) :
    Integrity v steps p q init verify (fun s => (out s).1) :=
  HayateFull.transfer _ _ _ _ _ _ _ ok.1 fun y c' =>
    HayateByteSecurity.protocol17 _ c' steps q init verify domain hq cap prof u
      a b c out (fixed _ _ _ _ _ _ _ _ _ _ _ _ ok y)

theorem one16
    (a : Names n S HayateSingle.f16)
    (b : Names n S HayateSingle.ks)
    (c : Collection n S G (HayateSingle.Fused g) (HayateSingle.Switching h) prof 162 1)
    (out : Packet S (HayateSingle.Fused g) (HayateSingle.Switching h) prof 162 1)
    (ok : Refines (by decide) (by decide) (single16 prof) (singleKey prof)
      a b c out v steps init verify) :
    Integrity v steps p q init verify (fun s => (out s).1) :=
  HayateFull.transfer _ _ _ _ _ _ _ ok.1 fun y c' =>
    HayateByteSecurity.one16 _ c' steps q init verify domain hq cap prof
      a b c out (fixed _ _ _ _ _ _ _ _ _ _ _ _ ok y)

theorem one17
    (a : Names n S HayateSingle.f17)
    (b : Names n S HayateSingle.ks)
    (c : Collection n S G (HayateSingle.Prefixed g) (HayateSingle.Switching h) prof 156 1)
    (out : Packet S (HayateSingle.Prefixed g) (HayateSingle.Switching h) prof 156 1)
    (ok : Refines (by decide) (by decide) (single17 prof) (singleKey prof)
      a b c out v steps init verify) :
    Integrity v steps p q init verify (fun s => (out s).1) :=
  HayateFull.transfer _ _ _ _ _ _ _ ok.1 fun y c' =>
    HayateByteSecurity.one17 _ c' steps q init verify domain hq cap prof
      a b c out (fixed _ _ _ _ _ _ _ _ _ _ _ _ ok y)

end
end FormalProof4FHE.HasteBoots.HayateFullSecurity
