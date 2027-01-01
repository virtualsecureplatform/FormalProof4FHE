module
public import FormalProof4FHE.HasteBoots.HayateJointSurfacePrefixOverflow

@[expose] public section
/-! Compile public setup, the bounded Rust reader and the review into one verification program. -/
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
def Examined (cfg : Suite l r) (obj : Setup → Bool → Value α)
    (a : Setup) (pk : Key) (w : World) (ctx : Contexts) (run : VerifierRun α) :=
  ∃ log, Observed (run (ctx.roots a w pk)) w log ∧ Review cfg obj ctx a pk w log

def Checked (cfg : Suite l r) (key : Setup → Key)
    (obj : Setup → Bool → Value α) (event : Event full R) :=
  ∀ a z y, (∃ w, derive (hash w) a = y ∧ event a w z) →
    ∃ run : VerifierRun α, ∀ w, derive (hash w) a = y → event a w z →
      Examined cfg obj a (key a) w y.bank run

def atRoots (cfg : Suite l r) (obj : Setup → Bool → Value α) (a : Setup)
    (runner : VerifierRun α) (keys : Roots × List Bytes) :=
  process cfg obj a keys.2 (runner keys.1)

def atLabels (cfg : Suite l r) (obj : Setup → Bool → Value α)
    (a : Setup) (pk : Key) (runner : Labels → VerifierRun α) (y : Labels) :=
  (prepare full a pk y.bank.rotation y.bank.switching).bind (atRoots cfg obj a (runner y))

def verify (cfg : Suite l r) (obj : Setup → Bool → Value α)
    (a : Setup) (pk : Key) (runner : Labels → VerifierRun α) :=
  (load a).bind (atLabels cfg obj a pk runner)

def checks (cfg : Suite l r) (key : Setup → Key)
    (obj : Setup → Bool → Value α) (plan : Setup → Output full R → Labels → VerifierRun α) :
    After.Readers full R l r :=
  fun d u a _ z =>
    ((verify cfg obj a (key a) (plan a z)).map fun x => x.getD (After.emptyReport full l r)) d u

theorem result
    (pass : Examined cfg obj a pk w (derive (hash w) a).bank (runner (derive (hash w) a))) :
    ∀ᶠ d in atTop, ∃ report,
      ((verify cfg obj a pk runner).eval w d).result (table full w) = some report ∧
      After.exposed cfg pk a (table full w) report ∧
      ((verify cfg obj a pk runner).eval w d).cost (table full w) ≤ 2^40 := by
  obtain ⟨log,run,review⟩ := pass
  let y := derive (hash w) a
  have keys : (prepare full a pk y.bank.rotation y.bank.switching).Gives w
      (y.bank.roots a w pk,CallLog.prefixQueries y.bank a pk w) 2113565 :=
    prepare_ok (Range.public_keys _ _ _ _)
  filter_upwards [Inventory.load_ok a w full,keys,audited run review] with d labels ready success
  obtain ⟨report,replied,shown,cost⟩ := success
  obtain ⟨first,one⟩ := evaluated_bind (load a)
    (congrArg (atLabels cfg obj a pk runner) labels.1)
  obtain ⟨second,two⟩ := evaluated_bind (prepare full a pk y.bank.rotation y.bank.switching)
    (congrArg (atRoots cfg obj a (runner y)) ready.1)
  refine ⟨report,first.trans (second.trans replied),shown,?_⟩
  rw [Nat.add_assoc] at cost
  exact (one.trans_le (Nat.add_le_add labels.2
    (two.trans_le (Nat.add_le_add_right ready.2 _)))).trans cost
end Caller.Capped

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
