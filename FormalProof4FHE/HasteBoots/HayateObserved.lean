module
public import FormalProof4FHE.HasteBoots.HayateResult

@[expose] public section
/-!
# The compact check on the actual verifier log

The verifier's final state determines its claim, names and
optional packet. Its adaptive queries supply the hash log.
Log size and agreement are conclusions of the instrumentation.
-/
namespace FormalProof4FHE.HasteBoots.HayateObserved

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
open HayateAfter (Machine)
open HayateReversible (Circuit)
open HayateClean (Work)
open HayateJournal (State tape digest trim chance)
open HayateOnce (Output transcript halted conflict passed Receipt Proof)
open HayateResult (Check Sound)
open HayateQueryCosts (combined)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000

variable {D χ B S V P A : Type} {bs : List Bool} {play : P → HayateScript.Script A bs}
    {view : HayatePresentation.View play}

def pull (a : Reader D S view) (f : V → S) : Reader D V view where
  name z := a.name (f z)
  prev := a.prev
  parse := a.parse

abbrev Packet (S P P' : Type) (prof : Protocol16BlowupProfile) (r k : ℕ) :=
  S → Claim k × Option (Proof P P' prof r k)

variable [DecidableEq D] [DecidableEq χ] {k r : ℕ} {P' : Type}
    {prof : Protocol16BlowupProfile}

def receipt (out : Packet S P P' prof r k) (z : State χ S) : Receipt χ P P' prof r k :=
  ⟨(out z.1).1,trim z.2,HayateJournal.bounded _,(out z.1).2⟩

variable {X Y X' Y' : Type}
    {g j n g' j' n' : ℕ} {xs ys xs' ys' : List Bool}
    {v : P → Role r 18 g j n (mainBill r) X Y xs ys}
    {w : P' → Role (26*k+13) 11 g' j' n' keyBill X' Y' xs' ys'}
    {main : Reading v (@Claim.main k)} {key : Reading w (@Claim.key k)}
    {left : Certificate main} {right : Certificate key}
    {m : Seen v} {s : Seen w}
    (enc : χ ↪ Input) (size : r ≤ 138*1024+192) (small : k ≤ 1024)
    (rot : Schema left m (HayateStagePrefix.main prof r))
    (sw : Schema right s (HayateStagePrefix.key prof small))
    (a : Reader D S m) (b : Reader D S s)
    (out : Packet S P P' prof r k)

def check : Check D χ S k where
  claim z := (out z).1
  accept t z := halted a b (tape t) z.1 ∨ conflict enc (receipt out z) ∨
    passed enc size small rot sw a b (tape t) z.1 (receipt out z)
  loss t z := halted a b (tape t) z.1 ∨ conflict enc (receipt out z) ∨
    passed enc size small rot sw a b (tape t) z.1 (receipt out z) ∧
      HayateSecurity.fails (out z.1).1
  covers _ _ ok bad := ok.imp_right (fun h => h.imp_right fun pass => ⟨pass,bad⟩)

def message := transcript enc size small rot sw
  (pull a (Prod.fst : State χ S → S)) (pull b Prod.fst) (fun _ z => receipt out z)

variable [Fintype D] [Nonempty D] [Fintype χ] [Nonempty χ] [Fintype B] [DecidableEq B]
    (u : Machine D χ S) (steps : ℕ) (p : Circuit D χ B) (q : ℕ)
    (init : Work D χ B → S) (hr : Fits (bill v)) (hs : Fits (bill w))
    (limit : q+steps ≤ 2^64+2^40)
include hr hs limit

theorem charged :
    chance u steps p q init (HayateJoint.observe (message enc size small rot sw a b out).actual)
      ≤ combined (2*(q+steps)) := by
  obtain ⟨R,hR,dR,c,project,h⟩ :=
    HayateAfter.realizes (HayateJournal.track u) p q (HayateJournal.start ∘ init) steps
  unfold chance
  rw [← h]
  exact HayateCoherent.all c enc size small rot sw (pull a (Prod.fst ∘ project))
    (pull b (Prod.fst ∘ project)) (fun _ z => receipt out (project z)) hr hs limit

theorem sound (cap : steps ≤ 2^40) :
    Sound (check enc size small rot sw a b out) u steps p q init := by
  apply HayateResult.sound _ _ _ _ _ _ limit
  refine (HayateJournal.mono u steps p q init ?_).trans
    (charged enc size small rot sw a b out u steps p q init hr hs limit)
  intro t z loss
  let h := HayateJournal.result u t (init z) steps
  refine ⟨loss,?_⟩
  change HayateConsistency.agrees (if halted a b (tape t) h.1 then [] else trim h.2) (digest t)
  split
  · simp [HayateConsistency.actual]
  rw [HayateJournal.untouched u t _ steps cap]
  exact HayateJournal.consistent _ _ _ _

end
end FormalProof4FHE.HasteBoots.HayateObserved
