module
public import FormalProof4FHE.HasteBoots.HayateTranscriptCheck

@[expose] public section
/-!
# Transferring the bound to an ordinary decision

The pointwise requirement uses the actual log without truncating
it. The verifier has no access to a history decoder. Its accepting
runs must have a chronological record, pass the equations and
agree on public phase data. The collision and sampler cases are
included in the probability bound.
-/
namespace FormalProof4FHE.HasteBoots.HayateRefinement

open InputIndexedOracle (World)
open HayateByteDomain (D right)
open HayateByteCalls (Verifier final tapes machine run old)
open HayateRole (Role)
open HayateRolePrefix (Seen)
open HayateStage (mainBill keyBill)
open HayateCircuit (Claim Reading)
open HayateCertified (Certificate)
open HayateExecution (bill)
open HayateNamed (Schema)
open HayateRoleHistory (Names)
open HayateObserved (Packet)
open HayateTranscriptCheck (Collection uniform check accepted included)
open HayateReversible (Circuit)
open HayateClean (Work)
open HayateHalting (Fits)
open HayateMeasured (ordinary)
open HayateExternal (failed)
open HayateExtractor (recover)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500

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
    {B : Type} [Fintype B] [DecidableEq B]
    (verifier : Verifier m S) (steps : ℕ)
    (init : Work (D m) (HayateByteDomain.X m) B → S) (verify : S → Prop)

def Refines :=
  uniform size small rot sw a b c ∧
  ∀ (world : World) z, let s := run verifier world (init z) steps
    verify s → accepted (cert := cert) (cert' := cert') size small a b c out
      (HayateJournal.tape (tapes m world)) s (old verifier world (init z) steps)

variable (domain : 34 ≤ m) (cap : steps ≤ 2^40)
    (fit : Fits (bill v)) (fit' : Fits (bill w))
    (p : Circuit (D m) (HayateByteDomain.X m) B) (q : ℕ) (budget : q ≤ 2^64)
    (ok : Refines size small rot sw a b c out verifier steps init verify)

omit [Fintype B] [DecidableEq B] in
include cap ok in
theorem covers :
    HayateMeasured.Holds verifier steps init (fun t z => verify z.1 →
      HayateExternal.covers (check size small rot sw a b c out) (fun y => (out y).1) t z) := by
  intro world z pass
  refine ⟨included _ _ _ _ _ _ _ _ ok.1 _ _ ?_,rfl⟩
  have h := ok.2 world z
  rw [HayateByteCalls.faithful] at pass ⊢
  unfold final
  rw [HayateJournal.untouched _ _ _ _ cap]
  exact h pass

include domain cap fit fit' budget

theorem sound :
    HayateMeasured.Sound (check size small rot sw a b c out) verifier steps p q init := by
  let _ := HayateByteDomain.populated domain
  apply HayateMeasured.sound
  exact HayateObserved.sound _ _ _ _ _ _ _ _ (machine verifier) steps p q init
    fit fit' (Nat.add_le_add budget cap) cap

include ok

theorem verification :
    ordinary verifier steps p q init (failed verify (fun y => (out y).1)) ≤ 1/2^131 :=
  HayateExternal.exact _ _ _ _ _ _ _ _
    (sound _ _ _ _ _ _ _ _ _ _ _ domain cap fit fit' p q budget)
    (covers _ _ _ _ _ _ _ _ _ _ _ _ cap ok)

theorem recovery :
    ordinary verifier steps p q init (fun s => verify s ∧ recover (out s).1 = none) ≤ 1/2^131 :=
  HayateExternal.recovery _ _ _ _ _ _ _ _
    (sound _ _ _ _ _ _ _ _ _ _ _ domain cap fit fit' p q budget)
    (covers _ _ _ _ _ _ _ _ _ _ _ _ cap ok)

end
end FormalProof4FHE.HasteBoots.HayateRefinement
