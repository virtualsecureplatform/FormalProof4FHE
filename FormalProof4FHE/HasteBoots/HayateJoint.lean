module
public import FormalProof4FHE.HasteBoots.HayateXof
public import FormalProof4FHE.HasteBoots.HayateOnce

@[expose] public section
/-!
# Joint random function experiment

The verifier reads a whole tape at a challenge address and the
first 64 bytes at each other address. The prover can add the
whole response to its register at every address. The event includes
all sampler stops and all consistent logs containing a collision.
-/
namespace FormalProof4FHE.HasteBoots.HayateJoint

open InputIndexedOracle (Input)
open HayateProfiles (Tape)
open HayateCircuit (Claim Reading)
open HayateCertified (Certificate)
open HayateRole (Role)
open HayateRolePrefix (Seen)
open HayateStage (mainBill keyBill)
open HayateNamed (Schema)
open HayateSide (Visible)
open HayateRequests (Reader)
open HayateExecution (bill)
open HayateHalting (Fits)
open HayateSecurity (fails)
open HayateExtractor (recover)
open HayateOnce (Output transcript verifier)
open HayateQueryCosts (combined)
open HayateIntegrity (Decision)
open HayateMixed (Registers)
open HayatePurification (Hash)
open HayateRandomTape (Table parts)
open HayateXof (Circuit probability)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000

variable {D χ B V P A : Type} {bs : List Bool} {play : P → HayateScript.Script A bs}
    {view : HayatePresentation.View play}

def pull (a : Reader D V view) : Reader D (Visible χ V) view where
  name z := a.name z.2
  prev := a.prev
  parse := a.parse

abbrev Condition (D χ V : Type) := (D → Tape) → Hash χ → V → Prop

def observe (e : Condition D χ V) : Table D χ → V → Prop :=
  fun t => e (fun d => t (.inl d)) (fun x => (HayateRandomTape.split (t (.inr x))).1)

theorem project (y : χ → HayateRandomTape.Tail) (e : Condition D χ (Registers D χ B)) :
    HayateXof.lift y (observe e) = fun f h z => e f h z.2 := by
  funext f h z
  change e ((parts D χ) ((parts D χ).symm (y,f,h))).2.1
    ((parts D χ) ((parts D χ).symm (y,f,h))).2.2 z.2 = _
  rw [Equiv.apply_symm_apply]

variable {k : ℕ}
section tests
variable (check : Decision D χ V k)

def breach := observe (fun f h z => check.accept f h z ∧ fails (check.claim f z))

def missed := observe (fun f h z => check.accept f h z ∧ recover (check.claim f z) = none)

theorem same : missed check = breach check := by
  unfold missed breach
  exact congrArg observe (by funext f g z; rw [HayateExtractor.failure])

end tests

variable (check : Decision D χ (Registers D χ B) k)
    [Fintype D] [DecidableEq D] [Fintype χ] [DecidableEq χ] [Fintype B] [DecidableEq B]
    (p : Circuit D χ B)

def Sound (q : ℕ) :=
  let error := probability p q (breach check)
  probability p q (missed check) = error ∧
  error ≤ combined q ∧ error ≤ 1/2^131 ∧ (q ≤ 2^64+2^40 → error ≤ 1/2^133)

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
    (a : Reader D (Registers D χ B) m) (b : Reader D (Registers D χ B) s)
    (out : Output D (Registers D χ B) χ P P' prof r k)
    {q : ℕ} (hr : Fits (bill v)) (hs : Fits (bill w)) (hq : q ≤ 2 * (2^64+2^40))
include hr hs hq

theorem all :
    probability p q (observe (transcript enc size small rot sw a b out).actual) ≤ combined q := by
  apply HayateXof.transfer
  intro y
  rw [project]
  exact HayateOnce.all enc size small rot sw (pull a) (pull b) (fun f z => out f z.2)
    (HayateXof.simulate p y) hr hs hq

theorem sound : Sound (verifier enc size small rot sw a b out) p q := by
  have err : probability p q (breach (verifier enc size small rot sw a b out)) ≤ combined q := by
    apply HayateXof.transfer
    intro y
    unfold breach
    rw [project]
    exact (HayateOnce.sound enc size small rot sw (pull a) (pull b) (fun f z => out f z.2)
      (HayateXof.simulate p y) hr hs hq).2.1
  exact ⟨congrArg (probability p q) (same _),err,err.trans (HayateQueryCosts.large hq),
    fun h => err.trans (HayateQueryCosts.usual h)⟩

end
end FormalProof4FHE.HasteBoots.HayateJoint
