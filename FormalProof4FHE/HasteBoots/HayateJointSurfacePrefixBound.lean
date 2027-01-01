module
public import FormalProof4FHE.HasteBoots.HayateJointSurfacePrefixVerifier

@[expose] public section
/-! Obtain the joint adaptive PQ128 bound with an early-stop alternative for long successful runs. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 30000
set_option exponentiation.threshold 1024

open Filter
open HayateWide (Reads)
open Wire (Bytes)
open ByteOracle (Address)
open InputIndexedOracle (World)
open ByteOracle.Xof (table)
open ByteOracle.Xof.Deferred.Packed (RawStream)
open ByteOracle.Xof.Deferred.Packed
open ByteOracle.Xof.Deferred.Packed.Adaptive
open Submission (full)
namespace Caller.Capped
open MachineCode.Queries (visited visited_bind visited_length)
variable {α T X Y : Type} {w : World} {n d L : ℕ} {x : X} {y : Y}
    {xs ys zs : List Bytes} {p : Program L X} {q : Program L (Option X)}
open ByteOracle (Outer)
open HayateCallList (effective)
open Audit (Flag Clear indices entries)
variable {i : Outer full} {ds other : List (Outer full)} {m k : ℕ}
    {l : Circuit.Replay.Rotation k} {r : Circuit.Replay.Key k}
    {log : CallLog α} {left right : ArgumentsAt α}
    {run : Program full (Option (CallLog α))}
open ByteOracle.Xof (response)
open HayateDesign (Setup)
open HayateRustCalls (Value)
open HayateStatementWords (Key)
variable {cfg : Suite l r} {a : Setup} {pk : Key} {ctx : Contexts}
    {obj : Setup → Bool → Value α} {pre : List Bytes}
open ByteOracle.Xof (Long Output Event risk oracle)
open Wire.Replay.Single.Xof (hash)
open Inventory (Labels derive load)
open Caller.Game (VerifierRun)
open InputIndexedOracle (law)
open HayateAverage (mean)
open HayateWave (mass cut)
open MeasureTheory
variable {R : Type} {event : Event full R} {key : Setup → Key}
    {runner : Labels → VerifierRun α}
variable (proof : Checked cfg key obj event)
include proof

theorem Checked.compile :
    ∃ plan : Setup → Output full R → Labels → VerifierRun α,
      ∀ a w z, event a w z → ∀ᶠ j in atTop, After.test cfg key
        (checks cfg key obj plan j (Wire.Replay.Single.Xof.suffix full j w))
          a (Wire.Replay.Single.Xof.extra w) (table full w) z := by
  have select : ∀ a z y, ∃ run : VerifierRun α, ∀ w, derive (hash w) a = y → event a w z →
      Examined cfg obj a (key a) w y.bank run := by
    intro a z y
    by_cases wins : ∃ w, derive (hash w) a = y ∧ event a w z
    · exact proof a z y wins
    exact ⟨fun _ => Program.done none,fun w eq h => (wins ⟨w,eq,h⟩).elim⟩
  let plan := fun a z y => (select a z y).choose
  refine ⟨plan,?_⟩
  intro a w z win
  have pass := (select a z _).choose_spec w rfl win
  let total := fun x : Option (Report full l r) => x.getD (After.emptyReport full l r)
  filter_upwards [result (runner := plan a z) pass] with d success
  obtain ⟨report,read,seen,cost⟩ := success
  have step := evaluated_map (verify cfg obj a (key a) (plan a z)) total w d
  refine ⟨step.2.trans_le cost,?_⟩
  change After.exposed cfg (key a) a (table full w)
    ((((verify cfg obj a (key a) (plan a z)).map total).eval w d).result (table full w))
  rw [step.1,read]
  exact seen

variable [Fintype R] [DecidableEq R]
    (adv : Setup → Long full n R) (q : ℕ) (hq : q ≤ 2^64)
include hq

theorem Checked.envelope :
    ∃ u : Setup → World → ℝ, (∀ a, Integrable (u a) law) ∧
    (∀ a w, mass (cut (event a w)
      (HayateWide.Reversible.run (adv a) (oracle full n w) q)) ≤ u a w) ∧
    (mean fun a => ∫ w, u a w ∂law) ≤ 1 / (2:ℝ)^128 := by
  obtain ⟨plan,covered⟩ := proof.compile
  exact Caller.Game.Screened.estimates (cfg := cfg) (key := key) _ adv q hq covered

theorem Checked.sound : risk adv q event ≤ 1 / (2:ℝ)^128 := by
  obtain ⟨u,meas,major,cost⟩ := proof.envelope adv q hq
  refine le_trans (HayateAverage.mono ?_) cost
  exact fun a => integral_mono_of_nonneg
    (Eventually.of_forall fun _ => HayateWave.nonneg _) (meas a)
    (Eventually.of_forall (major a))
end Caller.Capped

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
