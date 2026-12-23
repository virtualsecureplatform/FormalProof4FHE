module
public import FormalProof4FHE.TFHE.PBSNibbleConditional
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Nibble
open Triple.Dormant
open Merge (Frame)
open Response (Fixed attach)
open Hybrid (Registers)
variable (t : Twiddles) (k : Response.Fixed)
variable (f : Registers) (os : List Op) (o : Op) (W : SwitchMasks)
variable {ι : Type} [Fintype ι] (C : Cells) (J : Sites) (P : ι → ℕ)

open scoped Classical
def covers := ∀ i j, J i = some j → ∃ a, P a = j

def patch (g : ι → Fin 2048) : Cells := fun j =>
  if h : ∃ a, P a = j then some (g h.choose) else C j

theorem respects_patch (hp : covers J P) (g : ι → Fin 2048) :
    respects (patch C P g) J := by
  intro i j h
  rw [patch,dite_eq_left (hp i j h)]
  rfl

def answer (b : Book) (j : ℕ) :=
  (fix (C j) (Merge.frame t (attach k W) (b.log j))).1

theorem faithful (b : Book) (h : ∀ j, j < os.length →
    b.log j = (replay t k f C os W).log j) :
    replay t k f (patch C P (answer t k W C b ∘ P)) os W = replay t k f C os W := by
  induction os with
  | nil => rfl
  | cons a l ih =>
    have ht (j) (hj : j < l.length) : b.log j = (replay t k f C l W).log j := by
      simpa only [replay,write,Function.update_of_ne hj.ne] using
        h j (by simp only [List.length_cons];omega)
    have he : b.log l.length = Hybrid.query (replay t k f C l W).regs a := by
      simpa only [replay,write,Function.update_self] using
        h l.length (by simp only [List.length_cons];omega)
    rw [replay,replay,ih ht,patch]
    split
    next hp =>
      rw [Function.comp_apply,hp.choose_spec,answer,he]
      rfl
    rfl

def actual := answer t k W C (replay t k f C os W) ∘ P

theorem follows :
    replay t k f (patch C P (actual t k f os W C P)) os W = replay t k f C os W :=
  faithful t k f os W C P _ (fun _ _ => rfl)
end Circuit.Nibble
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
