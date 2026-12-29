module
public import FormalProof4FHE.HasteBoots.HayateRustAdaptive

@[expose] public section
/-!
# Reading a branch from the verifier journal
-/
namespace FormalProof4FHE.HasteBoots.HayateRustJudge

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
open HayateObserved (Packet receipt pull)
open HayateSide (Visible Space)
open HayateRustSelector (Detector)
open HayateRustPanel (Panel)
open HayateRustScreen (Tagged Branch)
open HayateRustPrices (early)
open HayateDatabase (cache)
open HayateRecheck (table extends_log)
open HayateProbeFinding (Rule)
open HayateSecurity (fails)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {D χ B S V P A : Type} {bs : List Bool} {play : P → HayateScript.Script A bs}
    {view : HayatePresentation.View play}

variable [DecidableEq D] {J : Type} (which : Detector D J) (idx : J)
def pack (a : Reader D S view) (fits : Fits bs) : Panel D Tape S := ⟨bs,a.tests,fits⟩

theorem stops (enc : χ ↪ Input) (a : Reader D S view) (fits : Fits bs)
    (f : D → Tape) (project : Visible χ B → State χ S) (z : Space χ B)
    (free : z.2.CollisionFree) (hit : a.stopped f (project z.1).1) :
    early enc (HayateRustScreen.pull (pack a fits) (Prod.fst ∘ project)) f z := by
  obtain ⟨i,h⟩ := hit
  exact ⟨i,(Rule.on_free enc _ f z free).mpr h⟩

variable [DecidableEq χ] {k r : ℕ} {P' : Type} {prof : Protocol16BlowupProfile}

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

    (hr : Fits (bill v)) (hs : Fits (bill w))

def tagged (z : State χ S) :=
  let old := cache enc (table (trim z.2))
  Tagged which idx (pack a hr) z.1 old ∧ Tagged which idx (pack b hs) z.1 old

def judge : Branch enc which S idx where
  main := pack a hr
  key := pack b hs
  check f z := halted a b f z.1 ∨ conflict enc (receipt out z) ∨
    passed enc size small rot sw a b f z.1 (receipt out z) ∧ fails (out z.1).1 ∧
    tagged which idx enc a b hr hs z
  covers := by
    intro B project f z hit seen free
    let u := pull a (Prod.fst ∘ project)
    let y := pull b (Prod.fst ∘ project)
    by_cases stop : halted u y f z.1
    · rcases stop with l|r
      · exact .inl (stops enc a hr f project z free l)
      exact .inr (.inl (stops enc b hs f project z free r))
    obtain ⟨pass,err,tags⟩ := (hit.resolve_left stop).resolve_left
      (HayateOnce.clear enc (receipt out (project z.1)) free seen)
    let submitted := fun (_ : D → Tape) o => receipt out (project o)
    have bad := HayateOnce.covers enc size small rot sw u y submitted f z
    have either := bad ⟨.inr (.inr ⟨pass,err⟩),by
      change HayateConsistency.seen (if halted u y f z.1 then [] else trim (project z.1).2) z.2
      rwa [ite_eq_right stop]⟩ free
    have le := extends_log enc (trim (project z.1).2) seen
    have fresh := (HayateDatabase.free enc z.2).mp free
    right; right
    rcases either with l | r
    · left
      exact ⟨fun i => (which _).keeps le fresh (tags.1 i),l⟩
    right
    exact ⟨fun i => (which _).keeps le fresh (tags.2 i),r⟩
end
end FormalProof4FHE.HasteBoots.HayateRustJudge
