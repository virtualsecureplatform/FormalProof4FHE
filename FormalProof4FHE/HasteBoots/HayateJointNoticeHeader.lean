module
public import FormalProof4FHE.HasteBoots.HayateJointNoticeBorrow

@[expose] public section
/-! The direct header does not consult the later borrow frames.
The batched and prefixed headers already contain the complete root order. -/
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

open HayatePayload (Stream parent child)
open HayateReadPhases (Registry mid middle)
open HayateMultiplicity (Provided)
open HayateGkrMessages (Sent)
variable {f : Fields task}
open HayatePayload (atSlot)
open HayateRepresentable (serial mapped taken)
open HayateReadProducts (start afterMain one common readGate readPrefix readProduct readKeys readGates)
open HayatePackedMessages (Offset Posted)
open HayateLookupSources (rotationPlan switchingPlan)
open HayateMessageRead (both pair_eq)
open HayateLocations (Version)

open NativeBatch.Engine (Context)
open Joint.ByteOracle (Outer outer Hash enc)
open Joint.ByteOracle.Xof (receipt response)
open InputIndexedOracle (World)
open Joint.ByteOracle.Xof.Deferred (Request load messages)
open WhirTableSlots (Tables)
variable {L : ℕ} {off : ℕ} {cfg : NativeBatch.Manifest.Config}
    {source : Parser.Source k} {previous : Fin task.schedule.length →
      (Outer L → HayateProfiles.Tape) → Outer L → K}
    {body : task.P} {draw : Fin task.schedule.length → Outer L}
    {claim : Statement k} {xs : Stream}

open HayateParentBytes (Primary Secondary direct readMain readKey main_exact key_exact)
open HayateParentRoots (mainRoots keyRoots)
open HayatePublicClaim (recorded)
open HayateSetupBytes (Roots)
open HayateStatementWords (Key)
open Joint.Early (Preview)
open HayateJointOrder (Witness)
open WhirMultiProof (Descriptor)
variable {n t late : ℕ} {e : HayateDelayed.Plan} {u : Tables t} {v : Version}

namespace Headers

def make (direct : Prop) (e : HayateDelayed.Plan) (c : Roots n) : Header :=
  ⟨n,if direct then Preview.delayed e c else Preview.full c⟩

def bound (active : Prop) (e : HayateDelayed.Plan) (late : ℕ)
    (roots : List Digest) (u : Tables t) :=
  roots = List.ofFn u.commit ∧ (active → 0 < e.early ∧ Witness e late u.desc)

theorem explains {active : Prop} {c r : Roots n}
    (agrees : active → ∀ j : Fin n, j.val < e.early + e.keys → c j = r j)
    (same : ¬active → c = r)
    (h : bound active e late (List.ofFn r) u) : Display (make active e c) u := by
  obtain ⟨order,group⟩ := h
  have size : n = t := by simpa only [List.length_ofFn] using congrArg List.length order
  subst t
  obtain rfl : r = u.commit := List.ofFn_injective order
  by_cases d : active
  · obtain ⟨pos,w⟩ := group d
    refine Or.inr ⟨e,late,pos,w.1,fun _ => w,?_⟩
    rw [make,ite_eq_left d,Preview.reveal pos (agrees d)]
  exact Or.inl (by rw [make,ite_eq_right d,same d])

def main (x : Primary v k) := make (direct v k) HayateDelayed.rotation (mainRoots x 0)
def key (y : Secondary v k) := make (direct v k) HayateDelayed.switching (keyRoots y 0)

def rotation {u : Tables t} (x : Primary v k) (d : Roots 2) :=
  bound (direct v k) HayateDelayed.rotation 2 (HayateParentRoots.rotation x d) u

def switching {u : Tables t} (y : Secondary v k) (d : Roots 12) :=
  bound (direct v k) HayateDelayed.switching 12 (HayateParentRoots.switching y d) u

theorem rotation_header {x : Primary v k} {d : Roots 2} (h : rotation (u := u) x d) :
    Display (main x) u := by
  unfold main
  unfold rotation at h
  rw [← HayateParentRoots.values _ (HayateParentRoots.size x d)] at h
  refine explains (r := mainRoots x d) ?_ ?_ h
  · rintro ⟨rfl,rfl⟩
    exact HayateParentRoots.early_main x 0 d
  intro batch
  apply (HayateParentRoots.main_order ..).mpr
  rw [mainRoots,HayateParentRoots.values]
  simp only [HayateParentRoots.rotation,ite_eq_right batch]

theorem switching_header {y : Secondary v k} {d : Roots 12} (h : switching (u := u) y d) :
    Display (key y) u := by
  unfold key
  unfold switching at h
  rw [← HayateParentRoots.values _ (HayateParentRoots.key_size y d)] at h
  refine explains (r := keyRoots y d) ?_ ?_ h
  · rintro ⟨rfl,rfl⟩
    exact HayateParentRoots.early_key y 0 d
  intro batch
  apply (HayateParentRoots.key_order ..).mpr
  rw [keyRoots,HayateParentRoots.values]
  simp only [HayateParentRoots.switching,ite_eq_right batch]

end Headers

end Notice

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
