module
public import FormalProof4FHE.HasteBoots.HayateJointPQ
public import FormalProof4FHE.HasteBoots.HayateSwitchByteBad

@[expose] public section
/-! A single arbitrary reversible query to any address can be
implemented using two additive queries. Discard the extra registers
before reading the judge, including unused bytes of hash responses. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open HayateDesign (Setup Good checked_setup)
open HayateCircuit (Claim)
open PublicCoin (Response)
open NativeRootMessage (Digest)
open Circuit (Statement integrity)
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 1024

namespace Circuit.Replay
variable {a : Setup} {k : ℕ}
open Experiment (Table pcs outer)
open HayateSide (Memory Visible Space)
open HayateConsistency (seen agrees)
open HayateExceptions (loss)
open HayateRequests (Reader)
open HayateDatabase (cache)
open Wire (Bytes)
open Wire.Replay (Feed)
open Wire.Replay (Names Coins SetupTail frozen Covers)
open Verifier (Packet)

variable {D χ B : Type} [DecidableEq D] {dense : ℕ}

open Experiment (Record Clean Process supported)
open HayateLogTransfer (chance observed)
open HayateAverage (mean)
open HayateExtractor (recover evaluate)


variable [DecidableEq χ] {m : Rotation k} {s : Key k}



open HayateWide (Oracle Registers State)
open HayateWide.Reversible (Circuit probability keep)
open Wire.Replay.Single (divide Suffix)
open HayateClean (Work)
variable {R W Z : Type} {q : ℕ}

namespace Reversible

abbrev Output (D χ R : Type) := Work (Experiment.Address D) χ R
abbrev Whole (D χ : Type) := Oracle (Experiment.Address D) χ Response
abbrev OutputView (D χ R : Type) := State (Experiment.Address D) χ Response R

def pull (g : Z → W) (v : Judge D χ W a m s) : Judge D χ Z a m s where
  main := ⟨v.main.name ∘ g,v.main.prev,v.main.parse⟩
  key := ⟨v.key.name ∘ g,v.key.prev,v.key.parse⟩
  rotNames := v.rotNames ∘ g
  swNames := v.swNames ∘ g
  log f := v.log f ∘ g
  cap f z := v.cap f (g z)

def draws (t : Whole D χ) : Experiment.Table D := fun d => t (.inl d)
def hashes (t : Whole D χ) : HayatePurification.Hash χ := fun x => (divide (t (.inr x))).1

variable (enc : χ ↪ Bytes) (rest : SetupTail)
    (v : Judge D χ (Output D χ R) a m s)

def bad (dense : ℕ) (t : Whole D χ) (z : Output D χ R) :=
  v.actual enc rest dense (draws t) (hashes t) z

def missed (dense : ℕ) (t : Whole D χ) (z : Output D χ R) :=
  v.no_extraction enc rest dense (draws t) (hashes t) z

def project (z : OutputView D χ R) : Output D χ R := keep z.2

theorem lifted (f : Experiment.Table D) (h : HayatePurification.Hash χ)
    (t : χ → Suffix) (z : OutputView D χ R) :
    bad enc rest v dense (HayateWide.table divide f h t) (project z) ↔
      (pull project v).actual enc rest dense f h z := by
  have same : hashes (HayateWide.table divide f h t) = h := by
    funext x
    change (divide (divide.symm (h x,t x))).1 = _
    rw [divide.apply_symm_apply]
  rw [bad,same]
  rfl

variable [Fintype D] [Fintype χ] [Nonempty χ] [Fintype R] [DecidableEq R]
    (p : HayateWide.Reversible.Circuit (Experiment.Address D) χ Response R)

local instance registerEq : DecidableEq (Registers (Experiment.Address D) χ Response R) :=
  Wire.Replay.Single.Binding.publicEq (Experiment.Address D) χ Response R

theorem fixed (ok : Good liveRoots a) (hq : q ≤ 2^64+2^40) :
    probability p q (bad enc rest v dense) ≤ Experiment.total (2*q) := by
  rw [HayateWide.Reversible.measure,HayateWide.measured _ divide]
  refine HayateAverage.le fun t => ?_
  let sim := HayateWide.simulate (HayateWide.Reversible.simulate p) divide t
  refine le_trans ?_ ((pull project v).fixed enc rest sim (2*q) (dense := dense) (by omega) ok)
  refine HayateLogTransfer.mono sim (2*q) ?_
  intro f h z
  exact (lifted enc rest v f h t z).mp

theorem unit (e : Whole D χ → Output D χ R → Prop) :
    probability p q e ≤ 1 := by
  rw [HayateWide.Reversible.measure,HayateWide.measured _ divide]
  exact HayateAverage.le fun _ => Experiment.unit _ _

variable (tail : Setup → SetupTail)
    (out : ∀ a : Setup, Judge D χ (Output D χ R) a m s)
    (adv : Setup → HayateWide.Reversible.Circuit (Experiment.Address D) χ Response R)
    (q : ℕ)

def risk (dense : ℕ) := mean fun a =>
  probability (adv a) q (bad enc (tail a) (out a) dense)

def missing (dense : ℕ) := mean fun a =>
  probability (adv a) q (missed enc (tail a) (out a) dense)

omit [Nonempty χ] in
theorem same : missing enc tail out adv q dense = risk enc tail out adv q dense := by
  refine congrArg mean (funext fun a => congrArg (probability (adv a) q) ?_)
  funext t z
  rw [missed,bad,Judge.exact]

theorem sound (hq : q ≤ 2^64+2^40) :
    risk enc tail out adv q dense ≤ 6 / (2:ℝ)^268 + Experiment.total (2*q) :=
  Wire.Replay.average (checked_setup liveRoots liveHalf) (Experiment.nonneg _)
    _ (fun a => unit (adv a) _) (fun a ok => fixed enc (tail a) (out a) (adv a) ok hq)

theorem pq128 (hq : q ≤ 2^64+2^40) :
    risk enc tail out adv q dense ≤ 1 / (2:ℝ)^128 ∧
    missing enc tail out adv q dense ≤ 1 / (2:ℝ)^128 := by
  rw [same]
  have h := (sound enc tail out adv q (dense := dense) hq).trans (Experiment.doubled (by omega))
  exact ⟨h,h⟩

end Reversible
end Circuit.Replay

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
