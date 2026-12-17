module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeBanks

@[expose] public section
/-! Pack the source columns once, before evaluating any virtual column.
Equal commitments share a row exactly when their source words agree. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativePacked
open WhirHonestNativeProjection (Projection data query rows reg)
open WhirHonestNativeBook (book cfg input)
open WhirHonestNativeAllocation (equations gates)
open WhirLookupRegistration (Setup)
open WhirGkrTerminal (Column)
open WhirLookupLayout (Req)
open WhirGkrLayout (Chain)
open WhirJointSource (Values source offset)
open WhirLiftSource (original)
open WhirStageWire (Registration)
open WhirHonestRegisteredPlan (Member layout)
open NativeFields (Goldilocks)
noncomputable section

variable {s : Setup} {r : ℕ} (p : Projection s r) (c : Chain s equations gates)
    (cols : Req s.keys → Column (Fin p.slots))

def installed := { data p with columns := cols }

def register : Registration c (installed p cols) ((book p.alloc (query p c)).parts 0) :=
  let z := reg p c
  ⟨z.depth,z.fits,z.width,z.count,z.layout,z.row,z.query,z.low,z.off,z.cap,z.ref,
    z.route,z.number,z.address⟩

abbrev blocks := 2^((original c (data p)).toList.drop p.depth).length
abbrev Words := Fin (blocks p c) → ℕ → Fin p.slots → Goldilocks

def pack (x : Words p c) : Values r := fun j k =>
  if h : j.val < p.slots * blocks p c then
    let pair := (finProdFinEquiv (m := p.slots) (n := blocks p c)).symm ⟨j.val,h⟩
    x pair.2 k pair.1
  else 0

theorem packed (x : Words p c) (i : Fin p.slots) (b : Fin (blocks p c)) (k : ℕ) :
    pack p c x ((finProdFinEquiv (i,b)).castLE (rows p c)) k = x b k i := by
  unfold pack
  simp only [Fin.val_castLE]
  rw [dite_eq_left (show (finProdFinEquiv (i,b)).val < p.slots * blocks p c from
    (finProdFinEquiv (i,b)).isLt)]
  exact congrArg (fun t : Fin p.slots × Fin (blocks p c) => x t.2 k t.1)
    (finProdFinEquiv.symm_apply_apply (i,b))

abbrev branch (x : Words p c) :
    WhirStageReader.Branch c (installed p cols) (cfg p.alloc (query p c)) :=
  ⟨register p c cols,WhirHonestStageSampler.message _ 0
    (input p.alloc (query p c) (pack p c x)) (WhirHonestNativeStage.empty r)⟩


def address (u : MatrixFold.Cube (s.layers+1)) : Fin (blocks p c) × Fin (2^18) :=
  let pair := source (data p).shape u
  let q := original c (data p)
  let b := WhirLiftPhysical.split p.depth q.toList (q.cubeEquiv pair.1)
  (FlatMatrixFold.index _ b.1,offset (reg p c).width b.2 pair.2)

def Consistent (x : Words p c) := ∀ i j, p.roots i = p.roots j →
  ∀ b k, x b k i = x b k j

theorem read (x : Words p c) (same : Consistent p c x)
    (u : MatrixFold.Cube (s.layers+1)) (i : Fin p.slots) :
    WhirHonestPointers.get (pack p c x)
      (layout (branch p c cols x) (p.roots i) u) =
    x (address p c u).1 (address p c u).2.val i := by
  let d := installed p cols
  let j : WhirLiftSource.Rep d :=
    ⟨WhirUsedSources.rep d.bank i,WhirUsedSources.fixed d.bank i⟩
  have eq : WhirLiftPhysical.root d j = p.roots i := WhirUsedSources.same_root d.bank i
  rw [← eq]
  unfold layout WhirStageWire.publicLayout
  rw [(WhirLiftPhysical.unique d).extend_apply]
  exact (packed p c x j.val (address p c u).1 (address p c u).2.val).trans
    (same j.val i eq _ _)

theorem member (x : Words p c) (same : Consistent p c x)
    (ok : ∀ b k i, WhirHonestColumns.entry (x b k) (cols i) ∈ (s.keys.get i).table) :
    Member (branch p c cols x) (pack p c x) := by
  intro i u _
  unfold WhirHonestPointers.raw WhirGkrBooks.schema
  rw [WhirHonestPointers.renamed]
  have e := funext (read p c cols x same u)
  change WhirHonestColumns.entry (fun j => WhirHonestPointers.get (pack p c x)
    (layout (branch p c cols x) (p.roots j) u)) (cols i) ∈ _
  rw [e]
  exact ok _ _ _

def stage (x : Words p c) (same : Consistent p c x)
    (ok : ∀ b k i, WhirHonestColumns.entry (x b k) (cols i) ∈ (s.keys.get i).table) :
    WhirHonestNativeStage.Stage c (installed p cols) r :=
  ⟨cfg p.alloc (query p c),WhirHonestNativeBook.distinct _ _,register p c cols,
    input p.alloc (query p c) (pack p c x),0,fun _ => by simp,member p c cols x same ok⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestNativePacked
