module
public import FormalProof4FHE.TFHE.PBSColumnLawCompare
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Logged
open Triple.Dormant Hybrid Transcript
abbrev setup (k : Response.Fixed) := withRing (secret k.1) k.2.1
abbrev errors (k : Response.Fixed) := keyErrors k.2.2
variable (t : Twiddles) (d : ℕ) (k : Response.Fixed)
variable (v : Bits) (f : Registers) (o : Op)
local notation "S" => setup k
local notation "E" => errors k

def out (y : ColumnLaw.Cell) :=
  Layer.output (secret k.1) t k.2.2 (Seam.pick (secret k.1) y.2) y.1 k.2.1

def advance (y : ColumnLaw.Cell) : Registers := Shared.Circuit.push (out t k y) f

theorem output (u : Vector) (p : Z) :
    out t k (Seam.frame S p u) =
    Hybrid.ciphertext t k (Scalar.sample S p u) := by
  let w := Merge.representative (Transport.angles u)
  have he : Seam.bins w = Seam.bins u := by
    funext i
    apply Fin.ext
    exact congrArg (· % 2048) (congrArg Fin.val (congrFun (Merge.bins (Transport.angles u)) i))
  exact Seam.output (secret k.1) t k.2.2 k.2.1 (Scalar.sample S p u).1
    ((Seam.bins_pick (secret k.1) (Seam.bins u)).trans he.symm)

theorem actual (W : SwitchMasks) :
    advance t k f (ColumnLaw.observe S E (Hybrid.query f o) (mask S E (Hybrid.query f o) W)) =
    Hybrid.step t k f o W := by
  unfold advance ColumnLaw.observe Hybrid.step Hybrid.next
  rw [output,← Scalar.address,Response.read_eq t k W]
  rfl

def acceptsFrame (y : ColumnLaw.Cell) :=
  active (Hybrid.query f o) ∧ Hybrid.right d k (Hybrid.update v o) (advance t k f y) 0

theorem accepts_actual (W : SwitchMasks) :
    acceptsFrame t d k v f o (ColumnLaw.observe S E (Hybrid.query f o) (mask S E (Hybrid.query f o) W)) ↔
    Hybrid.keep t d k v f o W := by
  rw [acceptsFrame,actual]
  rfl
end Circuit.Logged
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
