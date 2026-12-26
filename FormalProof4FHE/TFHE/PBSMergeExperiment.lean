module
public import FormalProof4FHE.TFHE.PBSMergeStep
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Merge
open Triple.Dormant
/-- All primitive draws except the encryptions of primary inputs.
The switch and ring tables and their errors are part of one key. -/
abbrev Key := Secret × History.Sample

def keys (rows : RowLaws stock) := (uniform Secret).prod (History.law rows)
instance (rows : RowLaws stock) : IsProbabilityMeasure (keys rows) := by
  unfold keys; infer_instance

variable {n : ℕ}
def plug (w : Key × Inputs n) : Batch n := (w.1.1,w.2,w.1.2)

theorem regroup (rows : RowLaws stock) (n : ℕ) :
    MeasurePreserving plug ((keys rows).prod (inputLaw rows n)) (stockLaw rows n) := by
  have h₁ := measurePreserving_prodAssoc (uniform Secret) (History.law rows) (inputLaw rows n)
  have h₂ : MeasurePreserving Prod.swap ((History.law rows).prod (inputLaw rows n))
      ((inputLaw rows n).prod (History.law rows)) := Measure.measurePreserving_swap
  exact ((MeasurePreserving.id (uniform Secret)).prod h₂).comp h₁

theorem experiment (rows : RowLaws stock) (event : Batch n → Prop) :
    (stockLaw rows n).real (Set.ofPred event) =
      ((keys rows).prod (inputLaw rows n)).real {w | event (plug w)} :=
  ((regroup rows n).hasLaw.measureReal_eq (p := event) ((Set.to_countable _).measurableSet)).symm

abbrev Frame := Fin 2048 × Transport.Angles

def representative (a : Transport.Angles) : Vector := fun i =>
  ⟨min (32*(a i).val) 65535,by omega⟩

theorem bins (a : Transport.Angles) : Transport.angles (representative a) = a := by
  funext i
  apply Fin.ext
  simp only [Transport.angles,representative]
  have h := (a i).isLt
  omega

variable (t : Twiddles) (k : Key)

def maskOf (x : Cipher) :=
  mask (withRing (secret k.1) k.2.1) (keyErrors k.2.2.2) x k.2.2.1

def frame (x : Cipher) : Frame :=
  (cell (path (secret k.1) t k.2 x),Transport.angles (maskOf k x))

def result (z : Frame) :=
  extractCipher ((reference (secret k.1) (representative z.2) z.1
    (keyErrors k.2.2.2) t).state k.2.1 stock.n)

theorem as_vector (x : Cipher) :
    (path (secret k.1) t k.2 x).addr.mask = lift (maskOf k x) := by
  funext i
  exact (addr_val (withRing (secret k.1) k.2.1) (keyErrors k.2.2.2) x k.2.2.1 (some i)).symm
end Circuit.Merge
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
