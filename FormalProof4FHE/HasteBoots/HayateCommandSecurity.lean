module
public import FormalProof4FHE.HasteBoots.HayateCommandRun
public import FormalProof4FHE.HasteBoots.HayatePq128

@[expose] public section
/-!
# Conformance for a verifier driven by native transcript commands

The verifier accepts a decoded result at a command boundary. The
criterion concerns the public phase data and the packet checks.
Ordering and finite reads are consequences of the command language.
-/
namespace FormalProof4FHE.HasteBoots.HayateCommandSecurity

open InputIndexedOracle (Input)
open NativeRootMessage (Digest)
open TranscriptFrame (lengthLimit)
open HayateCommands (Driver Mode verifier accept)
open HayateCommandRun (setup)
open HayateByteDomain (D)
open HayateRole (Role)
open HayateRolePrefix (Seen)
open HayateStage (mainBill keyBill)
open HayateCircuit (Claim Reading)
open HayateCertified (Certificate)
open HayateExecution (bill)
open HayateNamed (Schema)
open HayateObserved (Packet)
open HayateActual (Decoded)
open HayateConformance (Valid Conforms)
open HayateClean (Work)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 24500

variable {m k r : ℕ} {S P P' : Type} {prof : Protocol16BlowupProfile}

def output (fallback : Claim k) (out : Packet S P P' prof r k) :
    Packet (Option (Mode S)) P P' prof r k
  | some (.ready _ y) => out y
  | _ => (fallback,none)

variable (a b : List Bool) (p : Driver S) (app : Input) (steps : ℕ) {B : Type}
    (init : Work (D m) (HayateByteDomain.X m) B → Digest × S)
    (fallback : Claim k) (out : Packet S P P' prof r k) (verify : S → Prop)

def passes (y : S) := verify y ∧ (out y).2.isSome = true

theorem decoded :
    Decoded a b (verifier m p) steps (setup app init)
      (accept (a.length + b.length) (passes out verify)) (output fallback out) := by
  intro t
  have h := t.pass
  unfold HayateActual.actual
  cases e : HayateXofReader.run (verifier m p) t.world (setup app init t.z) steps with
  | none => simp [e,accept] at h
  | some v =>
    rw [e] at h
    cases v with
    | pending => exact False.elim h
    | ready c y => exact Option.isSome_iff_exists.mp h.2.2

variable {X Y X' Y' : Type} {g j n g' j' n' : ℕ} {xs ys xs' ys' : List Bool}
    {v : P → Role r 18 g j n (mainBill r) X Y xs ys}
    {w : P' → Role (26*k+13) 11 g' j' n' keyBill X' Y' xs' ys'}
    {main : Reading v (@Claim.main k)} {key : Reading w (@Claim.key k)}
    {cert : Certificate main} {cert' : Certificate key}
    {u : Seen v} {u' : Seen w}
    (size : r ≤ 138*1024+192) (small : k ≤ 1024)
    (rot : Schema cert u (HayateStagePrefix.main prof r))
    (sw : Schema cert' u' (HayateStagePrefix.key prof small))
    (domain : 34 ≤ m)
    (fit : app.length < lengthLimit) (isParent : app ≠ HayateChildren.app)

include fit isParent in
theorem conforms
    (checked : Valid size small rot sw domain (output fallback out) (verifier m p) steps
      (setup app init) (accept ((bill v).length + (bill w).length) (passes out verify))
      (decoded _ _ p app steps init fallback out verify)) :
    Conforms size small rot sw domain (output fallback out) (verifier m p) steps (setup app init)
      (accept ((bill v).length + (bill w).length) (passes out verify)) :=
  ⟨HayateFinitePath.finishes _ _ _ _ _
    (HayateCommandRun.reads m p app steps _ init (passes out verify)),
   HayateCommandRun.ordered m p app fit isParent steps _ _ init _,
   decoded _ _ p app steps init fallback out verify,checked⟩

end
end FormalProof4FHE.HasteBoots.HayateCommandSecurity
