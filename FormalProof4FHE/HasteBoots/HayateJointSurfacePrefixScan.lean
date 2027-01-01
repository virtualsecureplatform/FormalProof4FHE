module
public import FormalProof4FHE.HasteBoots.HayateJointSurfacePrefixTake

@[expose] public section
/-! Report short samples and rejected pairs on a bounded prefix of the adaptive reader. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 200000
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
theorem evaluated_map (p : Program L X) (f : X → Y) (w : World) (d : ℕ) :
    ((p.map f).eval w d).result (table L w) = f ((p.eval w d).result (table L w)) ∧
    ((p.map f).eval w d).cost (table L w) = (p.eval w d).cost (table L w) := by
  simp only [Program.eval,Program.map,Program.bind,Reads.result_bind,Reads.cost_bind,
    Program.done,Reads.result,Reads.cost,Nat.add_zero,true_and]

theorem evaluated_bind (p : Program L X) {f : X → Program L Y} {t : Program L Y}
    (eq : f ((p.eval w d).result (table L w)) = t) :
    ((p.bind f).eval w d).result (table L w) = (t.eval w d).result (table L w) ∧
    ((p.bind f).eval w d).cost (table L w) =
      (p.eval w d).cost (table L w) + (t.eval w d).cost (table L w) := by
  subst t
  simp only [Program.eval,Program.bind,Reads.result_bind,Reads.cost_bind,true_and]

/-- This screen only needs the fixed response table. In particular, its
input list may depend on the answer prefix used by the evaluator. -/
theorem read_exact (w : World) (ds : List (Outer full)) (d : ℕ) :
    ((Audit.read ds).eval w d).result (table full w) = entries w ds ∧
    ((Audit.read ds).eval w d).cost (table full w) = ds.length := by
  induction ds with
  | nil => exact ⟨rfl,rfl⟩
  | cons i ds ih =>
    have eq : Experiment.shorten (table full w (.inl (.inr i))) = response full w i :=
      ByteOracle.Xof.circuit w i
    simp only [Program.eval,Audit.read,Reads.result,Reads.cost,Reads.result_bind,
      Reads.cost_bind,eq,List.length_cons,add_zero] at ih ⊢
    rw [ih.1,ih.2]
    exact ⟨rfl,rfl⟩

def exception (l : Circuit.Replay.Rotation k) (r : Circuit.Replay.Key k)
    (rows : List Audit.Row) : Option (Report full l r) :=
  if bad : ∃ i, Flag rows i then some (Audit.stoppedReport l r bad.choose) else none

def recover (l : Circuit.Replay.Rotation k) (r : Circuit.Replay.Key k)
    (xs : List Bytes) := (Audit.read (indices xs)).map (exception l r)

/-- A successful overflow test returns the first kind of report only.
It never needs a full log or a second opening. -/
theorem recover_flag (bad : ¬Clear w (indices xs)) (cfg : Suite l r)
    (a : Setup) (pk : Key) (d : ℕ) :
    ∃ report, ((recover l r xs).eval w d).result (table full w) = some report ∧
      After.exposed cfg pk a (table full w) report ∧
      ((recover l r xs).eval w d).cost (table full w) ≤ xs.length := by
  have flag := not_not.mp bad
  obtain ⟨rows,cost⟩ := read_exact w (indices xs) d
  have ok := evaluated_map (Audit.read (indices xs)) (exception l r) w d
  rw [rows,cost] at ok
  have choose : exception l r (entries w (indices xs)) =
      some (Audit.stoppedReport l r flag.choose) := by
    rw [exception,dite_eq_left flag]
  refine ⟨_,ok.1.trans choose,flag.choose_spec.exposed cfg pk a,?_⟩
  exact ok.2.trans_le (Audit.length.trans (List.length_filter_le _ _))
end Caller.Capped

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
