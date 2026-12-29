module
public import FormalProof4FHE.HasteBoots.HayateJoint
public import FormalProof4FHE.HasteBoots.HayateReversible

@[expose] public section
/-!
# Integrity against reversible random-function queries

The bound includes two additive calls per reversible query.
It permits 2^64 prover calls plus 2^40 verifier calls.
-/
namespace FormalProof4FHE.HasteBoots.HayateCoherent

open InputIndexedOracle (Input)
open HayateProfiles (Tape)
open HayateCircuit (Claim Reading)
open HayateCertified (Certificate)
open HayateRole (Role)
open HayateRolePrefix (Seen)
open HayateStage (mainBill keyBill)
open HayateNamed (Schema)
open HayateRequests (Reader)
open HayateExecution (bill)
open HayateHalting (Fits)
open HayateOnce (Output transcript verifier)
open HayateQueryCosts (combined)
open HayateIntegrity (Decision)
open HayateClean (Work keep)
open HayateJoint (observe breach missed same)
open HayateReversible (Circuit probability)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000

variable {D χ B P A : Type} {bs : List Bool} {play : P → HayateScript.Script A bs}
    {view : HayatePresentation.View play}

def pull (a : Reader D (Work D χ B) view) : Reader D (HayateMixed.Registers D χ B) view where
  name z := a.name (keep z)
  prev := a.prev
  parse := a.parse

variable {k : ℕ}
variable (check : Decision D χ (Work D χ B) k)
    [Fintype D] [DecidableEq D] [Fintype χ] [DecidableEq χ] [Fintype B] [DecidableEq B]
    (p : Circuit D χ B)

def Sound (q : ℕ) :=
  let error := probability p q (breach check)
  probability p q (missed check) = error ∧
  error ≤ combined (2*q) ∧ error ≤ 1/2^131

variable [Nonempty D] [Nonempty χ] {X Y P' X' Y' : Type}
    {r g j n g' j' n' : ℕ} {xs ys xs' ys' : List Bool}
    {v : P → Role r 18 g j n (mainBill r) X Y xs ys}
    {w : P' → Role (26*k+13) 11 g' j' n' keyBill X' Y' xs' ys'}
    {main : Reading v (@Claim.main k)} {key : Reading w (@Claim.key k)}
    {left : Certificate main} {right : Certificate key}
    {m : Seen v} {s : Seen w} {prof : Protocol16BlowupProfile}
    (enc : χ ↪ Input) (size : r ≤ 138*1024+192) (small : k ≤ 1024)
    (rot : Schema left m (HayateStagePrefix.main prof r))
    (sw : Schema right s (HayateStagePrefix.key prof small))
    (a : Reader D (Work D χ B) m) (b : Reader D (Work D χ B) s)
    (out : Output D (Work D χ B) χ P P' prof r k)
    {q : ℕ} (hr : Fits (bill v)) (hs : Fits (bill w)) (hq : q ≤ 2^64+2^40)
include hr hs hq

theorem all :
    probability p q (observe (transcript enc size small rot sw a b out).actual) ≤ combined (2*q) := by
  rw [HayateReversible.measure]
  exact HayateJoint.all (HayateReversible.simulate p) enc size small rot sw (pull a) (pull b)
    (fun f z => out f (keep z)) hr hs (Nat.mul_le_mul_left 2 hq)

theorem sound : Sound (verifier enc size small rot sw a b out) p q := by
  have err : probability p q (breach (verifier enc size small rot sw a b out)) ≤ combined (2*q) := by
    rw [HayateReversible.measure]
    exact (HayateJoint.sound (HayateReversible.simulate p) enc size small rot sw (pull a) (pull b)
      (fun f z => out f (keep z)) hr hs (Nat.mul_le_mul_left 2 hq)).2.1
  exact ⟨congrArg (probability p q) (same _),err,
    err.trans (HayateQueryCosts.large (Nat.mul_le_mul_left 2 hq))⟩

end
end FormalProof4FHE.HasteBoots.HayateCoherent
