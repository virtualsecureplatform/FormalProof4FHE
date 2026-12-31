module
public import FormalProof4FHE.HasteBoots.HayateJointNoticeFields

@[expose] public section
/-! Compute a circuit view from its published message. Any
completion of the message gives the same view, so the analytical
reader does not need the proof body or any future challenges. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open HayateDesign NativeFields
open HayateGoldSix (K)
open NativeRootMessage (Digest)
open HayateProfiles (Tape)
open HayateCubic (Pool)
open HayateBundles (Tuple)
open HayateGkr (Output)
open HayateHistory (Page)
open HayateBranches (announced)
open NativeBatch.Engine.Context (before circuit ReaderConfig)
open Joint.Early (Header Display)
open Circuit Circuit.Replay
set_option maxRecDepth 32000
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 1024

namespace Notice
variable {i : Fin 6} {k : ℕ} {goal : Circuit.Statement k → Prop} {task : Spec i k goal}
    {a : Setup}

open ByteOracle (Outer)
namespace Fields
variable (g : Fields task)

def complete (a : Setup) (l : List HayateProfiles.Tape) (pair : Header × g.News) :
    Option (task.Panel a) :=
  if h : ∃ p, g.present a p l = pair.2 then
    some ⟨pair.1,circuit task a h.choose l⟩ else none

theorem publish (ind : task.independent) (a : Setup) (p : task.P) (l : List HayateProfiles.Tape) (h : Header) :
    g.complete a l (h,g.present a p l) = some ⟨h,circuit task a p l⟩ := by
  have existsBody : ∃ q, g.present a q l = g.present a p l := ⟨p,rfl⟩
  rw [complete,dite_eq_left existsBody,g.agrees ind a _ _ l existsBody.choose_spec]

abbrev Reader := Page → List HayateProfiles.Tape → Option (Header × g.News)
variable {L : ℕ}

def build (a : Setup) (cfg : NativeBatch.Manifest.Config) (offset : ℕ)
    (source : g.Reader) (previous : Fin task.schedule.length →
      (Outer L → HayateProfiles.Tape) → Outer L → K) : ReaderConfig task a L where
  shape := cfg
  offset := offset
  pre _ p l := (source p l).bind (g.complete a l)
  prev := previous

theorem built (ind : task.independent) (a : Setup)
    {cfg : NativeBatch.Manifest.Config} {offset : ℕ}
    {source : g.Reader} {previous : Fin task.schedule.length →
      (Outer L → HayateProfiles.Tape) → Outer L → K}
    (p : task.P) (l : List HayateProfiles.Tape) (j : Fin task.schedule.length) (z : Page)
    {h : Header} (supplied : source z l = some (h,g.present a p l)) :
    (g.build a cfg offset source previous).pre j z l = some ⟨h,circuit task a p l⟩ := by
  simp only [build,supplied,Option.bind_some]
  exact g.publish ind a p l h

end Fields

end Notice

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
