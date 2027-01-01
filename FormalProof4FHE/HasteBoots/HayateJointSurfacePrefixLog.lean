module
public import FormalProof4FHE.HasteBoots.HayateJointSurfacePrefixOperations

@[expose] public section
/-! Track ordinary keys while method calls and deferred opening calls interleave. -/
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
/-- Ordinary addresses seen so far, including the leg in progress. -/
def listed (log : CallLog α) := (log.openings.flatMap Prod.snd) ++ log.pending
def track (s : State α T) := listed (watch s)

theorem issued (log : CallLog α) (xs : List Bytes) :
    listed (log.issue xs) = listed log ++ xs := by
  simp only [listed,CallLog.issue,List.append_assoc]

theorem entered (log : CallLog α) (args : ArgumentsAt α) :
    listed (log.enter args) = listed log := by
  simp [listed,CallLog.enter]

theorem listed_pair (left right : ArgumentsAt α) (xs ys : List Bytes) :
    listed (CallLog.pair left right xs ys) = xs ++ ys := by
  simp [listed,CallLog.pair]

theorem requests_map (p : Program L X) (f : X → Y) (w : World) (d : ℕ) :
    requests (p.map f) w d = requests p w d := by
  simp only [requests,Program.map,Program.eval,Program.bind,visited_bind,Program.done,visited,
    List.append_nil]

theorem extend_method (ok : step.Responds obj a w (project s) ans exit tag) :
    ∀ᶠ d in atTop, Extends track s (after s exit tag)
      (requests (step.read obj a (project s)) w d) := by
  cases ok with
  | @script code ans state stop ops xs run =>
    filter_upwards [script_path run] with d path
    rw [Method.read,requests_map,path.2]
    exact ⟨xs,issued (watch s) xs,List.Sublist.refl _⟩
  | pcs =>
    apply Eventually.of_forall
    intro d
    refine ⟨[],?_,List.nil_sublist _⟩
    rw [List.append_nil]
    exact entered _ _

theorem traced_method (ok : step.Responds obj a w (project s) ans exit tag) :
    Delivers counter w ((step.read obj a (project s)).map (Option.map (attach s)))
      s ans (after s exit tag) track := by
  have reads := ok.gives.map (Option.map (attach s))
  filter_upwards [reads,extend_method ok] with d result path
  refine ⟨result.1,?_,?_⟩
  · rw [MachineCode.Erasure.counted]
    exact Nat.add_le_add_left result.2 _
  change Extends track _ _ (requests _ w d)
  rw [requests_map]
  exact path

theorem traced (ok : table₀.Handles obj a w lib) :
    Implements counter w (table₀.backend obj a).observed (instrument lib (table₀.note obj a w))
      track := by
  refine ⟨ok.payload,ok.cleanup,?_⟩
  intro i j s mem req ans y issued
  obtain ⟨⟨answer,next⟩,raw,eq⟩ := Option.map_eq_some_iff.mp issued
  cases eq
  obtain ⟨tag,run⟩ := ok.response i j _ _ _ _ _ raw
  simp only [Router.note,Method.run_iff.mpr run]
  exact traced_method run
end Caller.Capped

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
