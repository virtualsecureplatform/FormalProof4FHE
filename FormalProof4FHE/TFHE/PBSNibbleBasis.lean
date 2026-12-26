module
public import FormalProof4FHE.TFHE.PBSNibbleBudget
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
open Double (red red_unit)
variable (b : Book) (n : ℕ) (o : Op)
local notation "X" => Hybrid.query b.regs o

def influence (L : HistoryLog) (n : ℕ) (j : ℕ) (d : Direction) :=
  ∀ l, l < n → coeff (L l) d = if j = l then 1 else 0

def full (L : HistoryLog) (n : ℕ) := ∀ j, j < n → ∃ d, influence L n j d

def silent (L : HistoryLog) (n : ℕ) (d : Direction) :=
  ∀ j, j < n → coeff (L j) d = 0

def responds (b : Book) (n : ℕ) (o : Op) (z : Z) :=
  ∃ d, silent b.log n d ∧ coeff (Hybrid.query b.regs o) d = z

theorem full_of_independent (L : HistoryLog)
    (h : History.independent (List.ofFn (fun j : Fin n => L j.val))) : full L n := by
  intro j hj
  obtain ⟨d,hd⟩ := History.onto _ h (fun i => if j = i.val then 1 else 0)
  refine ⟨d,fun l hl => ?_⟩
  have ht := congrFun hd ⟨l,by simpa only [List.length_ofFn] using hl⟩
  simpa only [History.response,List.get_eq_getElem,List.getElem_ofFn] using ht

theorem remove (h : full b.log n)
    (he : ∀ j, j < n → ∀ d, influence b.log n j d → red (coeff X d) = 0)
    (d : Direction) (s : Finset (Fin n)) :
    ∃ e, (∀ j ∈ s, coeff (b.log j.val) e = 0) ∧ red (coeff X e) = red (coeff X d) := by
  induction s using Finset.induction with
  | empty => exact ⟨d,by simp,rfl⟩
  | @insert j s hj ih =>
    obtain ⟨e,hs,hx⟩ := ih
    obtain ⟨v,hv⟩ := h _ j.isLt
    refine ⟨History.adjust e v (-coeff (b.log j.val) e),?_,?_⟩
    · intro i hi
      rw [History.linear,hv _ i.isLt]
      rcases Finset.mem_insert.mp hi with rfl|hh
      · simp
      have hn : j.val ≠ i.val := fun heq => hj ((Fin.ext heq).symm ▸ hh)
      rw [ite_eq_right hn,mul_zero,add_zero,hs i hh]
    rw [History.linear,map_add,map_mul,he _ j.isLt v hv,mul_zero,add_zero,hx]
end Circuit.Nibble
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
