module
public import FormalProof4FHE.TFHE.PBSProfileWord
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Profile
open Triple.Dormant Coupled
abbrev Step := List Op × Op

def steps : List Op → List Step
  | [] => []
  | o::os => (os,o) :: steps os

theorem length (os : List Op) : (steps os).length = os.length := by
  induction os <;> simp_all [steps]

variable {d n : ℕ} (bits : Fin (n+1) → Bool) (t : Twiddles)
local notation "source" => Shared.Circuit.source bits

def label (v : Batch (n+1)) (j : Step) :=
  let s := secret v.1
  let f := Circuit.inputs bits v.1 v.2.1
  (logic source (j.2::j.1) 0, code s t v.2.2 (request s t f v.2.2 j.1 j.2))

/-- Selection depends only on the intended bit and the actual rotation code.
It does not inspect the error or the correctness of the gate. -/
def first (j : Step) (v : Batch (n+1)) :=
  label bits t v j ∉ history (secret v.1) t v.2.2 source
    (Circuit.inputs bits v.1 v.2.1) j.1

theorem remembered (v : Batch (n+1)) (os : List Op) (h : ¬ Radius.missed bits t d v os)
    (b : Bool) (x : Cipher)
    (hx : (b,code (secret v.1) t v.2.2 x) ∈ history (secret v.1) t v.2.2 source
      (Circuit.inputs bits v.1 v.2.1) os) :
    Aggregate.close (secret v.1) d (responseAt (secret v.1) t v.2.2 x) b := by
  induction os with
  | nil => simp [history] at hx
  | cons o os ih =>
    rw [history,List.mem_cons] at hx
    rcases hx with he|he
    · obtain ⟨hb,hc⟩ := Prod.mk.inj he
      rw [hb,same_response _ _ _ _ _ hc,← response_eq]
      exact Radius.earlier bits t v (o::os) h 0 (by simp)
    exact ih (not_or.mp h).1 he

theorem novel (v : Batch (n+1)) (os : List Op) (o : Op)
    (h : ¬ Radius.missed bits t d v os)
    (hf : ¬ accurate d bits t v (o::os) 0) : first bits t (os,o) v := by
  intro he
  apply hf
  rw [accurate,response_eq]
  exact remembered bits t v os h _ _ he
end Circuit.Profile
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
