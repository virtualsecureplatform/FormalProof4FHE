module
public import FormalProof4FHE.TFHE.PBSConeModel
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Cone
open Double Triple.Dormant

variable {n : ℕ} (bits : Fin (n+1) → Bool) (t : Twiddles)

theorem gate_value (s : Setup stock) (w : Sample) (f : ℕ → Cipher) (os : List Op) (o : Op) :
    wires s t f (o::os) w 0 =
      nand (withRing s w.1) w.2.1 t w.2.2 (wires s t f os w o.1) (wires s t f os w o.2) := rfl

theorem gate_logic (f : ℕ → Bool) (os : List Op) (o : Op) :
    logic f (o::os) 0 = Gate.nand.truth (logic f os o.1) (logic f os o.2) := rfl

theorem local_eq (os : List Op) (o : Op) (v : Batch (n+1)) :
    Fiber.localMiss bits t (code n os o) (root n os o) v ↔ Fiber.localMiss bits t os o v := by
  obtain ⟨hl,hr⟩ := logic_pair bits os o
  obtain ⟨hu,hv⟩ := wires_pair bits v.1 v.2.1 v.2.2 t os o
  simp only [Fiber.localMiss,Aggregate.fault,ok,Aggregate.good,gate_value,gate_logic,
    hl,hr,hu,hv]

theorem same_event (os : List Op) (o : Op) :
    Layer.failedHere bits t os o =
    Layer.failedHere bits t (code n os o) (root n os o) := by
  funext v
  exact propext (and_congr_right fun _ => (local_eq bits t os o v).symm)

def schedule (n : ℕ) (os : List Op) (o : Op) := root n os o :: code n os o

def fits (n d : ℕ) (os : List Op) (o : Op) :=
  Layer.shallow os o ∨ ((schedule n os o).length ≤ d ∧ Slide.check n (schedule n os o))

instance fitsDec (n d : ℕ) (os : List Op) (o : Op) : Decidable (fits n d os o) := by
  unfold fits Layer.shallow
  infer_instance

def accepts (n d : ℕ) : List Op → Prop
  | [] => True
  | o::os => accepts n d os ∧ fits n d os o

instance acceptsDec (n d : ℕ) (os : List Op) : Decidable (accepts n d os) := by
  induction os with
  | nil => exact isTrue trivial
  | cons o os ih =>
    rw [accepts]
    exact instDecidableAnd

theorem includes_shallow (d : ℕ) (os : List Op) (h : Layer.twoLayers os) : accepts n d os := by
  induction os with
  | nil => exact trivial
  | cons o os ih => exact ⟨ih h.1,.inl h.2⟩

end Circuit.Cone
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
