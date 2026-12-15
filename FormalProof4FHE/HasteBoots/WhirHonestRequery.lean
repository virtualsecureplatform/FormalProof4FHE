module
public import FormalProof4FHE.HasteBoots.WhirHonestRechain
public import FormalProof4FHE.HasteBoots.WhirHonestCheckedRoutes

@[expose] public section
/-! Replace the registered low query by the sampled chain's prefix.
All representatives use the same prefix, including when several of
them refer to the same slot. Unregistered slots retain their queries. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestRequery
open WhirLookupRegistration (Setup)
open WhirGkrLayout (Chain)
open WhirGkrTerminal (Data)
open WhirStageReader (Branch Spec)
open WhirLiftSource (original Rep)
open WhirHonestAddress (address lane move moved)
open WhirHonestRegisteredPlan (Member plan layout)
open WhirStageWire (publicLayout)
open WhirJointSource (point source Values)
open PackedSumcheckSubclaim (Query)
open WhirOtp (Memory)
open scoped Classical
noncomputable section

variable {s : Setup} {n m r : ℕ} {c : Chain s n m} {d : Data s}
    {cfg : Spec d.shape.extra r} (b : Branch c d cfg) (fresh : Chain s n m)

theorem length :
    ((original fresh d).toList.take b.reg.depth).length =
      ((original c d).toList.take b.reg.depth).length := by
  simp only [List.length_take,Query.length_toList]

def low : WhirStageRows.Query d.shape.extra where
  xs := (original fresh d).toList.take b.reg.depth
  fit := by rw [length b fresh]; exact b.reg.width

def used (j : Fin (cfg.t+1)) (i : ℕ) :=
  j = cfg.j ∧ ∃ rep, (b.reg.query rep).val = i

def replacement (j : Fin (cfg.t+1)) (i : Fin (cfg.shape.queries (finCongr cfg.book.count j)).val) :=
  if (used b j i.val) then low b fresh else (cfg.book.parts j).query i

def spec : Spec d.shape.extra r :=
  {cfg with book := {cfg.book with parts := fun j =>
    {cfg.book.parts j with query := replacement b fresh j}}}

theorem preserved (j : Fin (cfg.t+1)) (i : Fin (cfg.shape.queries (finCongr cfg.book.count j)).val)
    (unused : ¬ used b j i.val) :
    ((spec b fresh).book.parts j).query i = (cfg.book.parts j).query i :=
  ite_eq_right unused

theorem registered (rep : Rep d) :
    ((spec b fresh).book.parts cfg.j).query (b.reg.query rep) = low b fresh :=
  ite_eq_left (show used b cfg.j (b.reg.query rep).val from ⟨rfl,rep,rfl⟩)

def branch : Branch fresh d (spec b fresh) where
  payload := ⟨b.payload.head,b.payload.values,b.payload.cross,b.payload.middle,b.payload.suffix,
    b.payload.out,b.payload.rhs,b.payload.headLen,b.payload.midLen⟩
  reg := {
    depth := b.reg.depth
    fits := b.reg.fits
    width := (low b fresh).fit
    count := b.reg.count
    layout := fun rep u => b.reg.layout rep (move (WhirHonestRechain.high b fresh) u)
    row := b.reg.row
    query := b.reg.query
    low := fun rep => congrArg WhirStageRows.Query.xs (registered b fresh rep)
    off := b.reg.off
    cap := b.reg.cap
    ref := b.reg.ref
    route := b.reg.route
    number := b.reg.number
    address := b.reg.address }

theorem same : layout (branch b fresh) = layout b := by
  unfold layout publicLayout
  congr 1
  funext rep u
  let pair := source d.shape u
  let bits (chain : Chain s n m) :=
    WhirLiftPhysical.split (p := d.shape.extra) b.reg.depth (original chain d).toList
      ((original chain d).cubeEquiv pair.1)
  obtain ⟨hi,lo⟩ := address (p := d.shape.extra) (original fresh d) (original c d)
    pair.1 b.reg.depth
  change (b.reg.layout rep (move (WhirHonestRechain.high b fresh) (bits fresh).1)).map
      (fun j => (b.reg.row rep j,WhirJointSource.offset (branch b fresh).reg.width
        (bits fresh).2 pair.2)) =
    (b.reg.layout rep (bits c).1).map
      (fun j => (b.reg.row rep j,WhirJointSource.offset b.reg.width (bits c).2 pair.2))
  have h : move (WhirHonestRechain.high b fresh) (bits fresh).1 = (bits c).1 := moved _ hi
  have l := lane (length b fresh) lo (branch b fresh).reg.width b.reg.width pair.2
  rw [h]
  congr 1
  funext j
  exact congrArg (Prod.mk (b.reg.row rep j)) l

def stage (x : WhirHonestStageSampler.Plan cfg) : WhirHonestStageSampler.Plan (spec b fresh) where
  src := ⟨x.src.v,x.src.mode,x.src.layout,x.src.upper,x.src.flags,x.src.unused,x.src.extra⟩
  head := x.head
  middle := x.middle
  suffix := x.suffix
  size := x.size
  width := x.width

variable (x : WhirHonestStageSampler.Plan cfg) (ok : Member b x.src.v)
include ok

theorem retained : Member (branch b fresh) (stage b fresh x).src.v := by
  unfold Member
  rw [same]
  exact ok

theorem unchanged (tail : Memory) :
    plan (branch b fresh) (stage b fresh x).src.v tail (retained b fresh x ok) =
      plan b x.src.v tail ok := by
  unfold plan
  congr 1
  exact same b fresh

end
end FormalProof4FHE.HasteBoots.WhirHonestRequery
