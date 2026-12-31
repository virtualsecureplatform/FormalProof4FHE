module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceReserve

@[expose] public section
/-! Allow the decoding and replay of a measured proof to depend on the computed setup tags, profile and contexts. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateDesign (Setup)
open InputIndexedOracle (World law)
open HayateAverage (mean)
open HayateWave (mass cut)
open MeasureTheory
open HayateRustCalls (Value)
open TranscriptFrame (lengthLimit)
open ByteOracle.Xof (Long Output risk oracle)
open ByteOracle.Xof.Deferred.Packed (Suite wrong)
open ByteOracle.Xof.Deferred.Packed.Adaptive
open scoped Classical
noncomputable section
set_option maxHeartbeats 3300000
set_option maxRecDepth 30000
set_option exponentiation.threshold 1024

variable {L n k : ℕ} {α S D E R : Type} {l : Circuit.Replay.Rotation k} {r : Circuit.Replay.Key k}
    {cfg : Suite l r} {key : Setup → HayateStatementWords.Key} {obj : Setup → Bool → Value α}
    {program : Setup → Output L R → Drivers L α D E}

namespace Game
open Submission (full full_limit)
open ByteOracle.Xof (Event table)
open ByteOracle.Xof.Deferred.Packed
open Inventory (Labels derive load)
open Wire.Replay.Single.Xof (hash)
open Filter
variable {event : Event full R}

/-- The pair of readers may depend on responses to the seven initialization
queries. Conditional on these labels a pair must still work in every world. -/
def Prepared (cfg : Suite l r) (key : Setup → HayateStatementWords.Key)
    (obj : Setup → Bool → Value α) (event : Event full R) :=
  ∀ a z y, (∃ w, derive (hash w) a = y ∧ event a w z) →
    ∃ p : ReaderPair α, ∀ w, derive (hash w) a = y → event a w z →
      ∃ claim, Funded p cfg obj (key a) a w claim ∧ wrong claim

namespace Prepared

def verify (cfg : Suite l r) (key : Setup → HayateStatementWords.Key)
    (obj : Setup → Bool → Value α) (a : Setup) (program : Labels → ReaderPair α) :
    Program full (Report full l r) :=
  (load a).bind fun y => ((program y).submit cfg obj a).execute a (key a)

def checks (cfg : Suite l r) (key : Setup → HayateStatementWords.Key)
    (obj : Setup → Bool → Value α) (plan : Setup → Output full R → Labels → ReaderPair α) :
    After.Readers full R l r :=
  fun d u a _ z => verify cfg key obj a (plan a z) d u

theorem result {a : Setup} {w : World} {program : Labels → ReaderPair α}
    {claim : Circuit.Statement k}
    (ok : Funded (program (derive (hash w) a)) cfg obj (key a) a w claim)
    (bad : wrong claim) :
    ∃ report, (verify cfg key obj a program).Gives w report (2^40) ∧
      falseAcceptance cfg (key a) a w report := by
  obtain ⟨page,rot,sw,call,pass,ran,room⟩ := ok
  have read := ran.result pass full_limit
  refine ⟨_,?_,ran.exposed pass full_limit ((Nat.le_add_left _ _).trans room) bad⟩
  unfold verify
  exact Program.Gives.weaken (Program.Gives.bind (Inventory.load_ok a w full) read) room

variable (proof : Prepared cfg key obj event)
include proof

theorem compile :
    ∃ plan : Setup → Output full R → Labels → ReaderPair α,
      After.covered cfg key (checks cfg key obj plan) event := by
  have select : ∀ a z y, ∃ p : ReaderPair α, ∀ w, derive (hash w) a = y → event a w z →
      ∃ claim, Funded p cfg obj (key a) a w claim ∧ wrong claim := by
    intro a z y
    by_cases wins : ∃ w, derive (hash w) a = y ∧ event a w z
    · exact proof a z y wins
    exact ⟨inactive,fun w eq h => (wins ⟨w,eq,h⟩).elim⟩
  let plan := fun a z y => (select a z y).choose
  refine ⟨plan,?_⟩
  intro a w z win
  obtain ⟨claim,ok,bad⟩ := (select a z _).choose_spec w rfl win
  obtain ⟨report,read,seen⟩ := result (key := key) (program := plan a z) ok bad
  filter_upwards [read] with d success
  refine ⟨success.2,?_⟩
  change falseAcceptance cfg (key a) a w
    (((verify cfg key obj a (plan a z)).eval w d).result (table full w))
  rw [success.1]
  exact seen

variable [Fintype R] [DecidableEq R] (adv : Setup → Long full n R) (q : ℕ) (hq : q ≤ 2^64)
include hq

theorem envelope :
    ∃ u : Setup → World → ℝ, (∀ a, Integrable (u a) law) ∧
    (∀ a w, mass (cut (event a w)
      (HayateWide.Reversible.run (adv a) (oracle full n w) q)) ≤ u a w) ∧
    (mean fun a => ∫ w, u a w ∂law) ≤ 1 / (2:ℝ)^128 :=
  ByteOracle.Xof.Deferred.Packed.After.unbounded_envelope cfg key _ adv q full_limit hq
    proof.compile.choose_spec

theorem sound : risk adv q event ≤ 1 / (2:ℝ)^128 :=
  ByteOracle.Xof.Deferred.Packed.After.unbounded cfg key _ adv q full_limit hq
    proof.compile.choose_spec

end Prepared
end Game

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
