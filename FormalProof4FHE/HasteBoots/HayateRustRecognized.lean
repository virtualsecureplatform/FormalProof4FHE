module
public import FormalProof4FHE.HasteBoots.HayateRustJudge
public import FormalProof4FHE.HasteBoots.HayateFullSecurity

@[expose] public section
/-!
# Recovering branch tags on finite streaming executions
-/
namespace FormalProof4FHE.HasteBoots.HayateRustRecognized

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
open HayateRustSelector (Detector)
open HayateRustScreen (Branch)
open HayateTranscriptCheck (rotation switching check)
open HayateFullSecurity (Refines fixed)
open HayateHalting (Fits)
open HayateSecurity (fails)
open HayateJournal (tape)
open HayateDatabase (cache)
open HayateRecheck (table)
open HayateByteDomain (right)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open scoped Classical
noncomputable section
set_option maxHeartbeats 360000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {J : Type} {m : ℕ} (tag : Detector (D m) J) (idx : J)

def Ready {S B : Type} (v : Verifier m S) (steps : ℕ)
    (init : Work (D m) (X m) B → S) (accept : S → Prop) :=
  ∃ term : Branch (right m) tag S idx, ∀ base : World,
    HayateMeasured.Holds (short v base) steps init
      (fun t z => accept z.1 → term.check (tape t) z)

variable {k r : ℕ} {S G P P' : Type} {prof : Protocol16BlowupProfile}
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


def Known :=
  ∀ world z, let h := run verifier world (init z) steps
    verify h → (out h).2 ≠ none →
    let db := old verifier world (init z) steps
    (∀ i, (tag (a h i)).read db = some idx) ∧ (∀ i, (tag (b h i)).read db = some idx)

theorem ready [Fintype B] [DecidableEq B] (cap : steps ≤ 2^40)
    (ok : Refines size small rot sw a b c out verifier steps init verify)
    (labels : Known tag idx a b out verifier steps init verify)
    (mainFits : Fits (bill v)) (keyFits : Fits (bill w)) :
    Ready tag idx verifier steps init (fun h => verify h ∧ fails (out h).1) := by
  let mainR := (rotation size small rot a c).reader
  let keyR := (switching size small sw b c).reader
  refine ⟨HayateRustJudge.judge tag idx (right m) size small rot sw mainR keyR out
    mainFits keyFits,?_⟩
  intro base world z
  have data := (fixed size small rot sw a b c out verifier steps init verify ok base)
  have sem := data.2 world z
  have names := labels (combine m base world) z
  rw [← HayateXofReader.same,← HayateXofReader.log] at names
  rw [HayateByteCalls.faithful]
  rintro ⟨pass,bad⟩
  let state := HayateByteCalls.final (short verifier base) world (init z) steps
  have accepted := HayateTranscriptCheck.included size small rot sw a b c out data.1
    (tapes m world) state (by
      unfold state
      rw [HayateByteCalls.faithful]
      unfold HayateByteCalls.final
      rw [HayateJournal.untouched _ _ _ _ cap]
      exact sem pass)
  rcases accepted with stop | collision | proved
  · exact .inl stop
  · exact .inr (.inl collision)
  refine .inr (.inr ⟨proved,by rwa [HayateByteCalls.faithful],?_⟩)
  have present : (out state.1).2 ≠ none := by
    obtain ⟨q,e,_⟩ := proved
    exact fun no => by rw [show (out state.1).2 = some q from e] at no; contradiction
  have all := names pass (by unfold state at present; rw [HayateByteCalls.faithful] at present; exact present)
  unfold HayateRustJudge.tagged
  change let db := cache (right m) (table (HayateJournal.trim state.2))
         (∀ i, (tag (a state.1 i)).read db = some idx) ∧
         (∀ i, (tag (b state.1 i)).read db = some idx)
  unfold state
  rw [HayateByteCalls.faithful]
  unfold HayateByteCalls.final
  rw [HayateJournal.untouched _ _ _ _ cap]
  exact all
end
end FormalProof4FHE.HasteBoots.HayateRustRecognized
