module
public import FormalProof4FHE.HasteBoots.HayateJointNoticeVisible
public import FormalProof4FHE.HasteBoots.HayateStatementReader

@[expose] public section
/-! The direct verifier's witness-group loop checks the common
tree and the positions on both sides of the intervening key slots. -/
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

namespace Borrow
open Vectors (Descriptors Proof Pending tables)

def descriptor (d : Descriptors) (j : ℕ) : Descriptor :=
  ⟨d.trees.val[j]?.getD 0,d.slots.val[j]?.getD 0,d.sizes.val[j]?.getD 0⟩

def loop (d : Descriptors) (e : HayateDelayed.Plan) (late : ℕ) :=
  let total := d.trees.val.length
  0 < e.early ∧ e.early ≤ total ∧ e.keys ≤ total - e.early ∧
  late = total - e.early - e.keys ∧
  d.slots.val.length = total ∧ d.sizes.val.length = total ∧
  ∀ slot < e.early + late,
    let j := if slot < e.early then slot else slot + e.keys
    let h := descriptor d j
    h.tree = (descriptor d 0).tree ∧ h.slot.val = slot ∧ h.count.val = e.early + late

variable {width : Fin 1024} {d : Pending t width} {pf : Proof} {cap : ℕ}

theorem grouped (ok : Vectors.Dimensions d pf cap) (h : loop pf.directory e late) :
    0 < e.early ∧ Witness e late (tables d pf).desc := by
  obtain ⟨pos,first,second,len,_,_,test⟩ := h
  rw [ok.trees] at first second len
  refine ⟨pos,by omega,(descriptor pf.directory 0).tree,?_⟩
  intro i active
  let idx := if i.val < e.early then i.val else i.val-e.keys
  have range : idx < e.early + late := by unfold idx; split <;> omega
  have same : (if idx < e.early then idx else idx + e.keys) = i.val := by
    unfold idx
    split_ifs <;> omega
  have cmp := test idx range
  dsimp only at cmp
  rw [same] at cmp
  exact cmp

theorem accepted (ok : Vectors.Dimensions d pf cap)
    (pos : 0 < e.early) (h : Witness e late (tables d pf).desc) :
    loop pf.directory e late := by
  obtain ⟨len,root,agree⟩ := h
  unfold loop
  dsimp only
  rw [ok.trees,ok.sizes,ok.slots]
  refine ⟨pos,by omega,by omega,by omega,rfl,rfl,?_⟩
  intro s limit
  let j := if s < e.early then s else s + e.keys
  have range : j < t := by unfold j; split <;> omega
  have active : j < e.early ∨ e.early + e.keys ≤ j := by unfold j; split <;> omega
  have slot : (if j < e.early then j else j-e.keys) = s := by
    unfold j
    split_ifs <;> omega
  obtain ⟨a,b,c⟩ := agree ⟨j,range⟩ active
  have first := (agree ⟨0,by omega⟩ (.inl pos)).1
  exact ⟨a.trans first.symm,b.trans slot,c⟩

end Borrow

end Notice

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
