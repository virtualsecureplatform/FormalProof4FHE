module
public import FormalProof4FHE.HasteBoots.WhirHonestAddress

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirHonestRechain
open WhirLookupRegistration (Setup)
open WhirGkrLayout (Chain)
open WhirGkrTerminal (Data)
open WhirStageReader (Branch Spec)
open WhirLiftSource (original)
open WhirHonestAddress (address lane move moved)
open WhirHonestRegisteredPlan (Member plan layout)
open WhirStageWire (publicLayout)
open WhirJointSource (point source Values)
open PackedSumcheckSubclaim (Query)
open WhirOtp (Memory)
noncomputable section

variable {s : Setup} {n m r : ℕ} {c : Chain s n m} {d : Data s}
    {cfg : Spec d.shape.extra r} (b : Branch c d cfg) (fresh : Chain s n m)

def Prefix :=
  (original fresh d).toList.take b.reg.depth = (original c d).toList.take b.reg.depth

theorem empty (zero : b.reg.depth = 0) : Prefix b fresh := by
  simp [Prefix,zero]

theorem high :
    ((original fresh d).toList.drop b.reg.depth).length =
      ((original c d).toList.drop b.reg.depth).length := by
  simp only [List.length_drop,Query.length_toList]

variable (ok : Prefix b fresh)

def branch : Branch fresh d cfg where
  payload := b.payload
  reg := {
    depth := b.reg.depth
    fits := b.reg.fits
    width := by rw [show (original fresh d).toList.take b.reg.depth = _ from ok]; exact b.reg.width
    count := b.reg.count
    layout := fun rep u => b.reg.layout rep (move (high b fresh) u)
    row := b.reg.row
    query := b.reg.query
    low := fun rep => (b.reg.low rep).trans ok.symm
    off := b.reg.off
    cap := b.reg.cap
    ref := b.reg.ref
    route := b.reg.route
    number := b.reg.number
    address := b.reg.address }

theorem same : layout (branch b fresh ok) = layout b := by
  unfold layout publicLayout
  congr 1
  funext rep u
  let pair := source d.shape u
  let bits (chain : Chain s n m) :=
    WhirLiftPhysical.split (p := d.shape.extra) b.reg.depth (original chain d).toList
      ((original chain d).cubeEquiv pair.1)
  obtain ⟨hi,lo⟩ := address (p := d.shape.extra) (original fresh d) (original c d)
    pair.1 b.reg.depth
  change (b.reg.layout rep (move (high b fresh) (bits fresh).1)).map
      (fun j => (b.reg.row rep j,WhirJointSource.offset (branch b fresh ok).reg.width
        (bits fresh).2 pair.2)) =
    (b.reg.layout rep (bits c).1).map
      (fun j => (b.reg.row rep j,WhirJointSource.offset b.reg.width (bits c).2 pair.2))
  have h : move (high b fresh) (bits fresh).1 = (bits c).1 := moved _ hi
  have l := lane (congrArg List.length ok) lo (branch b fresh ok).reg.width b.reg.width pair.2
  rw [h]
  congr 1
  funext j
  exact congrArg (Prod.mk (b.reg.row rep j)) l

variable (v : Values r) (member : Member b v)
include ok member

theorem retained : Member (branch b fresh ok) v := by
  unfold Member
  rw [same]
  exact member

theorem unchanged (tail : Memory) :
    plan (branch b fresh ok) v tail (retained b fresh ok v member) = plan b v tail member := by
  unfold plan
  congr 1
  exact same b fresh ok

end
end FormalProof4FHE.HasteBoots.WhirHonestRechain
