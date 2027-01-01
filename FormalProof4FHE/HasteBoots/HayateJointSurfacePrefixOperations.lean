module
public import FormalProof4FHE.HasteBoots.HayateJointSurfacePrefixPath

@[expose] public section
/-! Match every imported transcript event to its reader keys, in order. -/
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
theorem Path.complete {s : Transcript} {a : Bytes} {g : NativeFieldVector.State}
    (pass : HayateStreamField.read w s a n = some g)
    (addr : fits L (HayateFieldRequest.address s a n)) (recLen : fits L (HayateFlow.receipt g)) :
    Path (L := L) (Adaptive.complete s a n) w
      (some (g,(finishField w g.phase).run.1)) [HayateFieldRequest.address s a n,HayateFlow.receipt g] := by
  unfold Adaptive.complete
  have first := Path.fetch addr (field_ok addr pass)
  have receipt : Path (L := L) (finalize g.phase) w (finishField w g.phase).run.1
      [HayateFlow.receipt g] :=
    (Path.get recLen 64).map (fun d =>
      absorb g.phase.pending 5 g.phase.label (TranscriptFrame.littleEndian 16 g.phase.consumed.length ++ d))
  exact first.next (ys := [HayateFlow.receipt g]) (receipt.map (fun r => some (g,r)))

theorem execute_path (ev : Event w start t stop xs) (size : ∀ x ∈ xs, Slice x) :
    Path (execute start (request t)) w (some (received w t stop xs)) xs := by
  cases ev with
  | hash a _ =>
    simp only [request,execute]
    exact Path.map _ (Path.get (size _ (List.mem_cons_self ..)).fits 64)
  | snapshot =>
    unfold request execute checkpoint
    exact Path.map _ (Path.get (size _ (List.mem_cons_self ..)).fits 64)
  | parent u a eq =>
    rw [request,execute,eq]
    unfold checkpoint
    exact Path.map _ (Path.get (size _ (List.mem_cons_self ..)).fits 64)
  | append => exact Path.done _
  | bytes a n _ _ _ =>
    simp only [request,execute]
    exact Path.map _ (Path.get (size _ (List.mem_cons_self ..)).fits n)
  | field a n z _ _ _ ok =>
    simp only [request,execute]
    exact Path.map _ (Path.complete ok (size _ (List.mem_cons_self ..)).fits
      (size (HayateFlow.receipt z) (by simp)).fits)
  | fork =>
    simp only [request,execute]
    exact Path.map _ (Path.get (size _ (List.mem_cons_self ..)).fits 64)
  | finish u a eq =>
    rw [request,execute,eq]
    simp only
    exact Path.map _ (Path.get (size _ (List.mem_cons_self ..)).fits 64)

theorem script_path (run : code.Returns w start x stop ts xs) :
    Path (code.read start) w (some (x,stop,ts,xs)) xs := by
  induction run with
  | done => exact Path.done _
  | @step c mid z t ts xs ys next d ev _ _ size _ ih =>
    rw [Script.read]
    exact (execute_path ev size).next (ih.map (Option.map (Script.prepend t xs)))
end Caller.Capped

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
