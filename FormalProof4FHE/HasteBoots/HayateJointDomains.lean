module
public import FormalProof4FHE.HasteBoots.HayateJointIssued
public import FormalProof4FHE.HasteBoots.HayateRequests

@[expose] public section
/-! Use a single challenge table for the PBS requests and
the two joint proofs. The latter use the draw tag followed by a
digest. The former use the first 576 limbs at a framed input. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open Wire PublicCoin
open HayateDesign (Setup)
open NativeRootMessage (Digest)
open Wire.Replay (Coins Names SetupTail Ledger searchCost)
abbrev ShortTape := HayateProfiles.Tape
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

abbrev Address (D : Type) := Digest ⊕ D
abbrev Table (D : Type) := Address D → Response

def pcs (f : Table D) : Coins := fun d => f (.inl d)
def shorten (v : Response) : ShortTape := HayateQuantumFold.firstBytes (by decide) v
def outer (f : Table D) : D → ShortTape := fun x => shorten (f (.inr x))

theorem update_pcs (f : Table D) (d : Digest) (y : Response) :
    pcs (Function.update f (.inl d) y) = Function.update (pcs f) d y := by
  funext x
  by_cases h : x = d <;> simp [pcs,Function.update,h]

theorem update_outer (f : Table D) (d : D) (y : Response) :
    outer (Function.update f (.inr d) y) = Function.update (outer f) d (shorten y) := by
  funext x
  by_cases h : x = d <;> simp [outer,Function.update,h]

def first (r : Rule Digest Response V) : Rule (Address D) Response V where
  name v := .inl (r.name v)
  read f
    | .inl d => r.read (pcs f) d
    | .inr _ => HayateRequests.pureProbe (fun _ => False)
  fixed f x y := by
    cases x with
    | inl d => simp only [update_pcs,r.fixed]
    | inr d => rfl

def second (r : Rule D ShortTape V) : Rule (Address D) Response V where
  name v := .inr (r.name v)
  read f
    | .inl _ => HayateRequests.pureProbe (fun _ => False)
    | .inr d => (r.read (outer f) d).map fun test => test ∘ shorten
  fixed f x y := by
    cases x with
    | inl d => rfl
    | inr d => simp only [update_outer,r.fixed]

theorem no_test (T : Type) [Fintype T] {ε : ℝ} (he : 0 ≤ ε) :
    ((@filter T (fun _ => False) (fun _ => Classical.propDecidable _) univ).card : ℝ) / Fintype.card T ≤ ε := by
  simpa only [filter_false,card_empty,Nat.cast_zero,zero_div] using he

theorem first_cheap {ε : ℝ} (he : 0 ≤ ε) {r : Rule Digest Response V} (cheap : r.cheap ε) :
    (first (D := D) r).cheap ε := by
  rintro f (d|x) old
  · exact cheap (pcs f) d old
  · exact no_test Response he

theorem second_cheap {ε : ℝ} (he : 0 ≤ ε) {r : Rule D ShortTape V} (cheap : r.cheap ε) :
    (second r).cheap ε := by
  rintro f (d|x) old
  · exact no_test Response he
  change HayateTape.fraction (fun v : Response =>
    (r.read (outer f) x).read old (HayateQuantumFold.firstBytes (by decide) v)) ≤ ε
  rw [HayateQuantumFold.prefix_law]
  exact cheap (outer f) x old

theorem first_hit (enc : X ↪ Bytes) (r : Rule Digest Response V) (f : Table D)
    (z : V × Memory X) (free : z.2.CollisionFree) :
    Rule.hit enc (first r) f z ↔ Rule.hit enc r (pcs f) z := by
  rw [Rule.on_free _ _ _ _ free,Rule.on_free _ _ _ _ free]
  rfl

theorem second_hit (enc : X ↪ Bytes) (r : Rule D ShortTape V) (f : Table D)
    (z : V × Memory X) (free : z.2.CollisionFree) :
    Rule.hit enc (second r) f z ↔ Rule.hit enc r (outer f) z := by
  rw [Rule.on_free _ _ _ _ free,Rule.on_free _ _ _ _ free]
  rfl

def expand (u : Tests D ShortTape V bs) : Tests (Address D) Response V bs where
  interrupt i := second (u.interrupt i)
  test i := second (u.test i)
  few i := second_cheap (by unfold HayateQueryCosts.stop; positivity) (u.few i)
  price i := second_cheap (HayateQueryCosts.charge_pos i) (u.price i)

theorem expand_loss (enc : X ↪ Bytes) (u : Tests D ShortTape (Visible X B) bs) (f : Table D)
    (z : Space X B) (free : z.2.CollisionFree) :
    loss enc (expand u) f z ↔ loss enc u (outer f) z := by
  simp only [loss,expand,second_hit _ _ _ _ free]

end Experiment

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
