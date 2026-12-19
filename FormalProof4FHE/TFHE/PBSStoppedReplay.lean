module
public import FormalProof4FHE.TFHE.PBSStoppedTrace
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Stopped
open Triple.Dormant Hybrid
open Merge (Frame)
open Hybrid (Bits Registers)
variable (t : Twiddles) (d : ℕ) (k : Response.Fixed) (v : Bits) (f : Registers)

def matchesLog (W : SwitchMasks) (r : Log) :=
  ∀ x ∈ r, Merge.frame t (Response.attach k W) x.1 = x.2

theorem origin (W : SwitchMasks) (os : List Op) : matchesLog t k W (trace t d k v f W os) := by
  induction os with
  | nil => simp [trace,matchesLog]
  | cons o os ih =>
    rw [trace]
    split
    · exact ih
    rw [matchesLog,List.forall_mem_cons]
    exact ⟨rfl,ih⟩

theorem replay (W V : SwitchMasks) (os : List Op)
    (h : matchesLog t k V (trace t d k v f W os)) :
    trace t d k v f V os = trace t d k v f W os ∧
    (Hybrid.fails t d k v f os V ↔ Hybrid.fails t d k v f os W) ∧
    (¬Hybrid.fails t d k v f os W → Hybrid.run t k f os V = Hybrid.run t k f os W) := by
  induction os with
  | nil => simp [trace,Hybrid.fails,Hybrid.run,wires,execute]
  | cons o os ih =>
    rw [trace] at h
    by_cases he : Hybrid.fails t d k v f os W
    · rw [ite_eq_left he] at h
      obtain ⟨hr,hf,_⟩ := ih h
      simp only [trace,he,hf.mpr he,ite_true,hr,cons,true_or,not_true_eq_false,
        false_implies,and_self,iff_self]
    rw [ite_eq_right he,matchesLog,List.forall_mem_cons] at h
    obtain ⟨hr,hf,hg⟩ := ih h.2
    have hv := mt hf.mp he
    have heq : Hybrid.frame t k (Hybrid.run t k f os W) o V =
        Hybrid.frame t k (Hybrid.run t k f os W) o W := h.1
    simp only [trace,he,hv,ite_false,hr,hg he,heq,cons,run_cons,Hybrid.step]
    simp

theorem shift (W : SwitchMasks) (os : List Op) (a : Direction) (u : Vector)
    (ha : covers (trace t d k v f W os) a) :
    matchesLog t k (W + move a u) (trace t d k v f W os) := by
  intro x hx
  rw [← Response.read_eq,unchanged _ _ _ _ _ _ (ha x hx),Response.read_eq]
  exact origin t d k v f W os x hx
end Circuit.Stopped
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
