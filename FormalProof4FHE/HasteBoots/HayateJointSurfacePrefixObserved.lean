module
public import FormalProof4FHE.HasteBoots.HayateJointSurfacePrefixLog

@[expose] public section
/-! Project the stronger replay relation onto the completed instrumented log. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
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
open NativeTranscript (Transcript finishField absorb)
open HayateRustTokens (Token Event)
open HayateFlow (Cursor)
open Logged (Script execute received request checkpoint)
variable {start stop : Cursor} {t : Token} {ts us : List Token}
    {code : Script X}
open MachineCode (Imports)
open MachineCode.Erasure (Base State watch counter project after Note attach instrument)
open MachineCode.Queries (Implements Delivers Extends)
open Logged (Method Router)
open HayateRustCalls (Value)
open HayateDesign (Setup)
open HayateRustUllbcCall (Reply)
variable {table₀ : Router α T} {s u : State α T} {lib : Imports (Base T)}
    {obj : Setup → Bool → Value α} {a : Setup} {step : Method α T} {ans : Reply}
    {exit : Base T} {tag : Note α} {log : CallLog α}
    {left right : ArgumentsAt α}
/-- A successful evaluator replay. Opening requests are charged in the
total, but only ordinary operations need to occur in the monitored list. -/
def Observed (p : Program full (Option (CallLog α))) (w : World) (log : CallLog α) :=
  ∀ᶠ d in atTop, (p.eval w d).result (table full w) = some log ∧
    (p.eval w d).cost (table full w) ≤ log.charge ∧
    (listed log).Sublist (requests p w d)

theorem observed {run : MachineCode.Queries.Plan full (State α T) X}
    (seen : Delivers counter w run s x u track) (empty : watch s = CallLog.empty) :
    Observed (run.map (Option.map fun pair => watch pair.2)) w (watch u) := by
  filter_upwards [seen] with d h
  obtain ⟨result,cost,more,eq,path⟩ := h
  rw [requests_map]
  unfold track at eq
  rw [empty] at eq
  change listed (watch u) = more at eq
  rw [eq]
  refine ⟨?_,?_,path⟩
  · rw [Program.eval,Program.map,Program.bind,Reads.result_bind]
    unfold Program.eval at result
    rw [result]
    rfl
  rw [Program.eval,Program.map,Program.bind,Reads.cost_bind]
  change (run.eval w d).cost (table full w) + 0 ≤ counter u
  exact (Nat.le_add_left _ _).trans cost

theorem Observed.gives {run : Program full (Option (CallLog α))}
    (pass : Observed run w log) : run.Gives w (some log) log.charge :=
  pass.mono fun _ h => ⟨h.1,h.2.1⟩
end Caller.Capped

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
