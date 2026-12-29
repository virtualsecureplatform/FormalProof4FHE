module
public import FormalProof4FHE.HasteBoots.HayateActual

@[expose] public section
/-!
# Sufficient conditions directly on an ordinary stream verifier

On a completed, nonexceptional run the verifier has to decode
a packet and satisfy the two sets of equations. Public data
must agree pairwise on the observable prefixes. All these
conditions concern actual accepting executions. The verifier
need not output addresses, a log or a history decoder.
-/
namespace FormalProof4FHE.HasteBoots.HayateConformance

open HayateByteDomain (D)
open HayateXofReader (Verifier run old)
open HayateRole (Role)
open HayateRolePrefix (Seen)
open HayateStage (mainBill keyBill)
open HayateCircuit (Claim Reading)
open HayateCertified (Certificate)
open HayateExecution (bill)
open HayateNamed (Schema)
open HayateRoleHistory (equations publicData)
open HayateObserved (Packet)
open HayateTranscriptCheck (first second)
open HayateFullSecurity (Refines)
open HayateActual (Case Decoded Ordered traces)
open HayateCalls (track tape names)
open HayateClean (Work)
open HayateRetries (Break)
open WhirMultiProof (Collision)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500

variable {m k r : ℕ} {S P P' : Type} {prof : Protocol16BlowupProfile}
variable {X Y X' Y' : Type} {g j n g' j' n' : ℕ} {xs ys xs' ys' : List Bool}
    {v : P → Role r 18 g j n (mainBill r) X Y xs ys}
    {w : P' → Role (26*k+13) 11 g' j' n' keyBill X' Y' xs' ys'}
    {main : Reading v (@Claim.main k)} {key : Reading w (@Claim.key k)}
    {cert : Certificate main} {cert' : Certificate key}
    {u : Seen v} {u' : Seen w}
    (size : r ≤ 138*1024+192) (small : k ≤ 1024)
    (rot : Schema cert u (HayateStagePrefix.main prof r))
    (sw : Schema cert' u' (HayateStagePrefix.key prof small))
    (domain : 34 ≤ m) (out : Packet S P P' prof r k)
    {B : Type}
    (verifier : Verifier m S) (steps : ℕ)
    (init : Work (D m) (HayateByteDomain.X m) B → S) (verify : S → Prop)

def Valid (h : Decoded (bill v) (bill w) verifier steps init verify out) :=
  let c := traces (bill v) (bill w) verifier steps init verify out h
  let a := names domain 0 (bill v) (S := S)
  let b := names domain (bill v).length (bill w) (S := S)
  publicData rot c.toRuns (first size small c) (fun z => (c.proof z).rotation) a ∧
  publicData sw c.toRuns (second size small c) (fun z => (c.proof z).switching) b ∧
  ∀ z, let claim := (out (c.state z).1).1
    equations (cert := cert) c.toRuns (first size small c) (fun y => (c.proof y).rotation)
      a z claim ∧
    equations (cert := cert') c.toRuns (second size small c) (fun y => (c.proof y).switching)
      b z claim

structure Conforms : Prop where
  finite : HayateFiniteRead.Finishes verifier steps init verify (fun s => (out s).1)
  ordered : Ordered (bill v) (bill w) verifier steps init verify
  decoded : Decoded (bill v) (bill w) verifier steps init verify out
  valid : Valid size small rot sw domain out verifier steps init verify decoded

theorem refines (ok : Conforms size small rot sw domain out verifier steps init verify) :
    Refines size small rot sw (names domain 0 (bill v)) (names domain (bill v).length (bill w))
      (traces (bill v) (bill w) verifier steps init verify out ok.decoded)
      (fun s => out s.1) (track verifier) steps (fun z => (init z,[])) (fun z => verify z.1) := by
  refine ⟨HayateFinitePath.recorded _ _ _ _ _ ok.finite,
    ⟨HayateActual.chronology _ _ _ _ _ _ _ _ ok.decoded ok.ordered,
     ok.valid.1,ok.valid.2.1⟩,?_⟩
  intro y z
  rw [HayateCalls.actual,HayateCalls.unchanged]
  dsimp only
  intro accept
  by_cases stop : Break y (bill v) (bill w) (tape verifier y (init z) steps)
  · rcases HayateRetries.interruption _ _ _ _ domain (run verifier y (init z) steps) stop with e|e
    · exact .inl e
    exact .inr (.inl e)
  by_cases collision : Collision (old verifier y (init z) steps)
  · exact .inr (.inr (.inl collision))
  let p : Case (bill v) (bill w) verifier steps init verify := ⟨y,z,accept,collision,stop⟩
  exact .inr (.inr (.inr ⟨p,rfl,rfl,rfl,HayateActual.proof _ _ _ _ _ _ _ ok.decoded p,
    ok.valid.2.2 p⟩))

end
end FormalProof4FHE.HasteBoots.HayateConformance
