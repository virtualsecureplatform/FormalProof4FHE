module
public import FormalProof4FHE.HasteBoots.HayateLogged
public import FormalProof4FHE.HasteBoots.HayateExtractor

@[expose] public section
/-!
# Two random functions and one terminal transcript

The real experiment samples the Fiat–Shamir table and the digest
table independently. It verifies the named log against the latter.
The reduction interprets the two packets at a single terminal
database. The earlier-snapshot loss of the classical cache argument
is absent. The uniform registration condition remains explicit.
-/
namespace FormalProof4FHE.HasteBoots.HayateLogGame

open InputIndexedOracle (Input)
open HayateProfiles (Tape)
open HayateRole (Role)
open HayateStage (mainBill keyBill)
open HayateRolePrefix (Seen)
open HayateExecution (bill)
open HayateCircuit (Claim Reading)
open HayateCertified (Certificate)
open HayateRequests (Reader)
open HayateLogged (Record admitted recovered)
open HayateExceptions (loss covered)
open HayateSide (Visible Space Memory)
open HayateDatabase (cache)
open HayateConsistency (seen agrees)
open HayateLogTransfer (Transcript chance)
open HayateTwoOracles (Program)
open HayateHalting (Fits)
open HayateQueryCosts (combined)
open HayateSecurity (fails no_failure)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 24000

variable {D χ V B P X Y P' X' Y' : Type} [DecidableEq D] [DecidableEq χ]
    {r g j n k g' j' n' : ℕ} {xs ys xs' ys' : List Bool}
    {v : P → Role r 18 g j n (mainBill r) X Y xs ys}
    {w : P' → Role (26*k+13) 11 g' j' n' keyBill X' Y' xs' ys'}
    {main : Reading v (@Claim.main k)} {key : Reading w (@Claim.key k)}
    {m : Seen v} {s : Seen w} {prof : Protocol16BlowupProfile}
    (enc : χ ↪ Input) (small : k ≤ 1024) (left : Certificate main) (right : Certificate key)
    (a : Reader D V m) (b : Reader D V s) (f : D → Tape) (z : V) (o : Record χ prof r k)

def interpretation (d : Memory χ) :=
  let old := cache enc d
  admitted a left f z old (HayateCommitted.main (HayateTerminal.first old o.main)) o.claim ∧
  admitted b right f z old (HayateCommitted.key small (HayateTerminal.second old o.key)) o.claim

def registered := ∀ d, seen o.log d → d.CollisionFree →
  interpretation enc small left right a b f z o d

def accept := a.stopped f z ∨ b.stopped f z ∨ registered enc small left right a b f z o

abbrev Output (D V χ : Type) [DecidableEq χ] (prof : Protocol16BlowupProfile) (r k : ℕ) :=
  (D → Tape) → V → Record χ prof r k

def transcript (out : Output D V χ prof r k) : Transcript D Tape χ V where
  log g u := (out g u).log
  check g u := accept enc small left right a b g u (out g u) ∧ fails (out g u).claim
  cap g u := (out g u).cap

variable (rot : Reader D (Visible χ B) m) (sw : Reader D (Visible χ B) s)
    (out : Output D (Visible χ B) χ prof r k)

theorem covers :
    covered enc rot.tests sw.tests (transcript enc small left right rot sw out) := by
  rintro g i ⟨⟨pass,wrong⟩,reads⟩ free
  by_contra! clean
  rcases pass with halt|halt|ok
  · exact Reader.uninterrupted _ _ _ _ free clean.1 halt
  · exact Reader.uninterrupted _ _ _ _ free clean.2 halt
  obtain ⟨hm,hk⟩ := ok i.2 reads free
  have safe := (HayateDatabase.free enc i.2).mp free
  have one := HayateTerminal.rotation_safe _ (out g i.1).main safe
  have two := HayateTerminal.switching_safe _ (out g i.1).key safe
  exact no_failure _ (recovered left g _ _ enc rot i free clean.1 one hm)
    (recovered right g _ _ enc sw i free clean.2 two hk) wrong

variable [Fintype D] [Fintype χ] [Fintype B] [DecidableEq B] (p : Program D Tape χ B)
    (q : ℕ)

def failure := chance p q (transcript enc small left right rot sw out).actual

def missed := chance p q (fun g h i =>
  accept enc small left right rot sw g i (out g i) ∧ agrees (out g i).log h ∧
    HayateExtractor.recover (out g i).claim = none)

theorem extracted :
    missed enc small left right rot sw out p q = failure enc small left right rot sw out p q := by
  unfold missed failure
  congr 1
  funext g h i
  simp only [Transcript.actual,transcript,HayateExtractor.failure,and_assoc,and_comm]

def Sound :=
  let error := failure enc small left right rot sw out p q
  missed enc small left right rot sw out p q = error ∧
  error ≤ combined q ∧ error ≤ 1/2^131 ∧ (q ≤ 2^64+2^40 → error ≤ 1/2^133)

theorem sound (hr : Fits (bill v)) (hs : Fits (bill w)) (hq : q ≤ 2 * (2^64+2^40)) :
    Sound enc small left right rot sw out p q := by
  have h := HayateExceptions.both p enc _ _ _ hq hr hs (covers enc small left right rot sw out)
  exact ⟨extracted _ _ _ _ _ _ _ _ _,h,h.trans (HayateQueryCosts.large hq),
    fun e => h.trans (HayateQueryCosts.usual e)⟩

end
end FormalProof4FHE.HasteBoots.HayateLogGame
