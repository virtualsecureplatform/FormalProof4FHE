module
public import FormalProof4FHE.HasteBoots.HayateQueryEvents
public import FormalProof4FHE.HasteBoots.HayateFullSecurity

@[expose] public section
/-!
# The same reader and packet for the query-counted simulation

The simulated state at successful completion carries the public
terminal step index. The reader projects it away. All role data,
earlier tapes and equations are left unchanged.
-/
namespace FormalProof4FHE.HasteBoots.HayateQueryRefinement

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
open HayateFullSecurity (Refines)
open HayateQueryRun (machine start position)
open HayateQueryEvents (Within decision)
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


def lift : Collection m (ℕ × S) G P P' prof r k where
  state z := (steps,c.state z)
  log := c.log
  tape := c.tape
  proof := c.proof

theorem valid (h : uniform size small rot sw a b c) :
    uniform size small rot sw (a ∘ Prod.snd) (b ∘ Prod.snd) (lift c steps) := h

theorem acceptedAt (f : D m → HayateProfiles.Tape) (s : S) (db : WhirMultiProof.Cache)
    (h : accepted (cert := cert) (cert' := cert') size small a b c out f s db) :
    accepted (cert := cert) (cert' := cert') size small
      (a ∘ Prod.snd) (b ∘ Prod.snd) (lift c steps) (out ∘ Prod.snd) f (steps,s) db := by
  rcases h with main|key|bad|⟨z,tape,state,log,ok⟩
  · exact .inl main
  · exact .inr (.inl key)
  · exact .inr (.inr (.inl bad))
  exact .inr (.inr (.inr ⟨z,tape,congrArg (Prod.mk steps) state,log,ok⟩))

theorem lifted (limit : ℕ) (cap : Within verifier steps limit init verify)
    (ok : Refines size small rot sw a b c out verifier steps init verify) :
    Refines size small rot sw (a ∘ Prod.snd) (b ∘ Prod.snd) (lift c steps)
      (out ∘ Prod.snd) (machine verifier steps) limit (start verifier steps ∘ init)
      (decision steps verify) := by
  refine ⟨HayateQueryEvents.finite verifier steps limit init verify cap (fun t => (out t).1) ok.1,
    valid _ _ _ _ _ _ _ _ ok.2.1,?_⟩
  intro world input
  have done := HayateQueryEvents.done verifier steps limit verify
    (w := world) (s := init input)
  dsimp only [Function.comp_apply]
  intro yes
  obtain ⟨bound,eq,h⟩ := done yes
  unfold position at eq
  rw [eq,HayateQueryLog.agree _ _ _ _ limit bound]
  exact acceptedAt size small a b c out steps _ _ _ (ok.2.2 world input h)

end
end
end FormalProof4FHE.HasteBoots.HayateQueryRefinement
