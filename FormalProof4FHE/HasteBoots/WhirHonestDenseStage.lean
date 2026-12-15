module
public import FormalProof4FHE.HasteBoots.WhirHonestDenseRows

@[expose] public section
/-! Build the reader and the terminal registration from the same dense
allocation. The caller chooses queries and the cube-to-table layout. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestDenseStage
open InputIndexedOracle
open WhirGoldFour (K)
open WhirStageWire (Shape Book Batch Registration)
open WhirStageReader (Spec)
open WhirStageOffsets (Table Routing maskStart)
open WhirStageWeights (usable)
open WhirHonestDenseRanks (Capacity)
open WhirHonestDenseBook (dense packed passes)
open WhirHonestDenseRows (size row assigned)
open WhirHonestDestinations (check)
open WhirLookupRegistration (Setup)
open WhirGkrLayout (Chain)
open WhirGkrTerminal (Data)
open WhirLiftSource (Rep original)
noncomputable section

variable {sh : Shape} {p r t : ℕ}

structure Layout (bk : Book sh p r t) where
  cap : Capacity bk
  start : ℕ
  space : maskStart sh start + 4 ≤ usable
  j : Fin (t+1)
  plain : (bk.parts j).transpose = id
  head : ℕ
  middle : ℕ
  gamma : Input → K
  base : Input → Batch r t

def spec (bk : Book sh p r t) (l : Layout bk) : Spec p r :=
  WhirStageOffsets.reader l.start (dense bk l.cap) l.j l.plain l.space l.head l.middle l.gamma l.base

theorem checked (bk : Book sh p r t) (l : Layout bk) :
    check (spec bk l).book = true := passes bk l.cap l.start

variable {s : Setup} {n m : ℕ} (c : Chain s n m) (d : Data s)
    (bk : Book sh d.shape.extra r t) (l : Layout bk)

structure Selection where
  depth : ℕ
  fits : depth ≤ d.shape.vars
  width : 2^((original c d).toList.take depth).length * (4+d.shape.extra) ≤ 2^18
  table : Rep d → Table sh (finCongr bk.count l.j)
  layout : ∀ rep, MatrixFold.Cube ((original c d).toList.drop depth).length →
    Option (Fin (size bk l.j (table rep)))
  query : Rep d → Fin (sh.queries (finCongr bk.count l.j)).val
  low : ∀ rep, ((bk.parts l.j).query (query rep)).xs = (original c d).toList.take depth

variable (a : Selection c d bk l)

def routing : Routing c d ((dense bk l.cap).parts l.j) where
  depth := a.depth
  fits := a.fits
  width := a.width
  count rep := size bk l.j (a.table rep)
  layout := a.layout
  row rep := row bk l.j (a.table rep)
  query := a.query
  low := a.low
  table := a.table
  size rep := l.cap.rows l.j (a.table rep)
  route rep := assigned bk l.j (a.table rep) l.cap

def registration : Registration c d ((spec bk l).book.parts (spec bk l).j) :=
  WhirStageOffsets.registration l.start _ (routing c d bk l a) l.space

theorem source (rep : Rep d) (i : Fin (size bk l.j (a.table rep))) :
    (registration c d bk l a).row rep i = row bk l.j (a.table rep) i := rfl

theorem offset (rep : Rep d) :
    (registration c d bk l a).off rep =
      WhirStageOffsets.rowStart sh l.start _ (a.table rep) (a.query rep) := rfl

end
end FormalProof4FHE.HasteBoots.WhirHonestDenseStage
