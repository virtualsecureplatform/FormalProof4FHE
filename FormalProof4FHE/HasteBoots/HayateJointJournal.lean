module
public import FormalProof4FHE.HasteBoots.HayateJointPrepared
public import FormalProof4FHE.HasteBoots.HayateHistory

@[expose] public section
/-! Recover parent and child transcript pages from public
query receipts. Only the digest calls that open history links need
to have been recorded. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open Wire Wire.Replay HayateDesign NativeFields
open NativeRootMessage (Digest)
open WhirTableSlots (Tables)
open HayateSide (Memory)
open HayateConsistency (Log seen)
open HayateDatabase (cache)
open Wire.Replay.Honest (Stored tree root)
open HayateGoldSix (K)
set_option maxRecDepth 18000
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 1024

variable {X : Type} {enc : X ↪ Bytes} {log : Log X} {d : Memory X}
    {a : Setup} {i : Fin 6} {t cap r : ℕ} {H : Hash}

namespace Journal
open HayateHistory (Page Mark Event read scan frames Pair Recorded)
open NativeChildSeedView (quote)

def held (enc : X ↪ Bytes) (log : Log X) (key : Bytes) (val : Digest) :=
  ∃ x, enc x = key ∧ ⟨x,val⟩ ∈ log

theorem present {key : Bytes} {val : Digest} (h : held enc log key val) (record : seen log d) :
    cache enc d key = some val := by
  obtain ⟨x,rfl,mem⟩ := h
  exact (HayateDatabase.atKey enc d x).trans (record _ mem)

inductive Link (enc : X ↪ Bytes) (log : Log X) : Mark → Event → Prop where
  | same (x : Bytes) : Link enc log (.inl x) (.inl x)
  | found {x : Bytes} {v : Digest} : held enc log x v → Link enc log (.inr v) (.inr x)

theorem restore {xs : List Mark} {ys : List Event}
    (links : List.Forall₂ (Link enc log) xs ys) (record : seen log d) :
    Recorded (cache enc d) xs ys := by
  induction links with
  | nil => exact .nil
  | cons l _ ih =>
    refine .cons ?_ ih
    cases l with
    | same => exact .same _
    | found h => exact .found (present h record)

structure Written (enc : X ↪ Bytes) (log : Log X) (key : Bytes) (p : Page) : Prop where
  links : List.Forall₂ (Link enc log) (scan (frames p.parent)) p.events
  size : HayateHistory.cost (scan (frames p.parent)) ≤ 4
  branch :
    (¬HayateHistory.isChild key ∧ key = p.parent ∧ p.active = none) ∨
    (HayateHistory.isChild key ∧ p.active = some key ∧
      ∃ v, quote key = some v ∧ held enc log p.parent v)

theorem Written.readback {key : Bytes} {p : Page}
    (h : Written enc log key p) (record : seen log d) (free : d.CollisionFree) :
    (HayateHistory.read key).read (cache enc d) = some p := by
  have safe := (HayateDatabase.free enc d).mp free
  obtain ⟨x,ys,act⟩ := p
  obtain ⟨links,size,branch⟩ := h
  dsimp only at branch
  rcases branch with ⟨head,rfl,rfl⟩|⟨head,rfl,v,quoted,stored⟩
  · exact HayateHistory.parent safe head (restore links record) size
  exact HayateHistory.child safe head quoted (present stored record) (restore links record) size

end Journal

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
