module
public import FormalProof4FHE.HasteBoots.HayateJointBudget

@[expose] public section
/-! One measured cache for the complete pair of role replays.
In particular both sets of outer checks and both projected-code
openings see the same frozen physical rows. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open Wire PublicCoin
open HayateDesign (Setup Good checked_setup)
open NativeRootMessage (Digest)
open Wire.Replay (Coins Names SetupTail Ledger searchCost)
open HayateSide (Memory Visible Space)
open HayateConsistency (Log seen agrees overhead)
open HayateLogTransfer (Transcript chance observed)
open HayateDatabase (Probe cache)
open HayateProbeFinding (Rule)
open HayateExceptions (Tests loss)
open HayateAverage (mean)
open HayateHalting (Fits)
open HayateQueryCosts (mult)
open Quantum OracleSpec
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 1024

namespace Experiment

variable {D V X B : Type} [DecidableEq D] {bs ks : List Bool} {a : Setup} {q : ℕ}

variable [DecidableEq X]

structure Record (D X V : Type) [DecidableEq D] [DecidableEq X] (bs ks : List Bool) where
  rot : Tests D ShortTape V bs
  sw : Tests D ShortTape V ks
  rotFits : Fits bs
  swFits : Fits ks
  main : V → Names
  key : V → Names
  log : Table D → V → Log X
  cap : ∀ f v, (loggedCells (log f v)).card ≤ 2^65

variable (enc : X ↪ Bytes) (parse : Parse) (rest : SetupTail)
    (r : Record D X (Visible X B) bs ks)

/-- The cache must work for all admitted typed packets. An output can
be ambiguous without changing the bound. -/
structure Clean (a : Setup) (f : Table D) (v : Visible X B) (d : Memory X) : Prop where
  good : Good liveRoots a
  free : d.CollisionFree
  seen : HayateConsistency.seen (r.log f v) d
  rot : ¬loss enc r.rot (outer f) (v,d)
  sw : ¬loss enc r.sw (outer f) (v,d)
  main : Verifier.extractsAll enc parse rest a (pcs f) (r.main v) (r.log f v) d
  key : Verifier.extractsAll enc parse rest a (pcs f) (r.key v) (r.log f v) d

def alarmsBoth (a : Setup) (f : Table D) (z : Space X B) :=
  alarms enc parse rest a r.main f z ∨ alarms enc parse rest a r.key f z

def checks (f : Table D) (z : Space X B) :=
  loss enc (expand r.rot) f z ∨ loss enc (expand r.sw) f z

def marked (a : Setup) (f : Table D) (z : Space X B) :=
  alarmsBoth enc parse rest r a f z ∨ checks enc r f z ∨ HayateMeasurement.collision z

theorem no_mark {f : Table D} {z : Space X B} (ok : Good liveRoots a)
    (log : seen (r.log f z.1) z.2) (safe : ¬marked enc parse rest r a f z) :
    Clean enc parse rest r a f z.1 z.2 := by
  have free : z.2.CollisionFree := Classical.byContradiction fun h => safe (.inr (.inr h))
  have hp : Dialogue.Protected 25 (ReplayJoint.Program a) :=
    fun w => extend_bound (protected_program (standard a) ok w) (by decide)
  exact ⟨ok,free,log,
    fun h => safe (.inr (.inl (.inl ((expand_loss enc _ f z free).mpr h)))),
    fun h => safe (.inr (.inl (.inr ((expand_loss enc _ f z free).mpr h)))),
    Verifier.uncharged enc parse rest log (uncharged enc parse rest (names := r.main)
      (f := f) (z := z) hp free (fun h => safe (.inl (.inl h)))),
    Verifier.uncharged enc parse rest log (uncharged enc parse rest (names := r.key)
      (f := f) (z := z) hp free (fun h => safe (.inl (.inr h))))⟩

variable [Fintype D] [Fintype X] [Fintype B] [DecidableEq B] (p : Process D X B)

theorem measured (hq : q ≤ 2 * (2^64+2^40)) :
    observed p q (marked enc parse rest r a) + overhead ≤ total q := by
  let left := alarms enc parse rest a r.main (D := D)
  let right := alarms enc parse rest a r.key (D := D)
  let clash := fun _ : Table D => HayateMeasurement.collision (X := X) (B := B)
  have hpcs : observed p q (alarmsBoth enc parse rest r a) ≤ searchCost q + searchCost q :=
    (HayateExceptions.union p q left right).trans (add_le_add
      (searched enc parse rest p r.main hq) (searched enc parse rest p r.key hq))
  have htests : observed p q (checks enc r) ≤ HayateQueryCosts.role q + HayateQueryCosts.role q :=
    (HayateExceptions.union p q _ _).trans (add_le_add
      (HayateExceptions.one p enc (expand r.rot) hq r.rotFits)
      (HayateExceptions.one p enc (expand r.sw) hq r.swFits))
  unfold total HayateQueryCosts.combined
  rw [← add_assoc (searchCost q + searchCost q)]
  refine add_le_add_left ?_ _
  exact (HayateExceptions.union p q (alarmsBoth enc parse rest r a)
    (fun f z => checks enc r f z ∨ clash f z)).trans (add_le_add hpcs
      ((HayateExceptions.union p q (checks enc r) clash).trans
        (add_le_add htests (HayateMeasurement.collisions enc p hq))))

end Experiment

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
