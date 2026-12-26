module
public import FormalProof4FHE.TFHE.PBSReserveBound
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Reserve
open Triple.Dormant Nibble
open scoped Classical
variable (L : HistoryLog) (n : ℕ)
variable (t : Twiddles) (k : Response.Fixed) (f : Hybrid.Registers)
    (V : SwitchMasks) (C : Cells) (os : List Op)

theorem prior (y : Cipher) : total (Function.update L n y) n = total L n := by
  unfold total
  refine congrArg Finset.card (Finset.filter_congr fun j hj => ?_)
  have hh := Finset.mem_range.mp hj
  unfold counts
  rw [Function.update_of_ne hh.ne,Pinned.before _ hh.le]

def hits (A : Pinned.Test) : List Op → ℕ
  | [] => 0
  | a::l => hits A l + if A l a (replay t k f C l V) then 1 else 0

def unrestricted : Pinned.Test := fun l a b =>
  Pinned.enabled (id : ℕ → ℕ) l.length a b

theorem equality :
    hits t k f V C unrestricted os = total (replay t k f C os V).log os.length := by
  induction os with
  | nil => simp [hits,total]
  | cons a l ih =>
    rw [hits,ih,List.length_cons,progress]
    simp only [replay,write,prior,counts,Function.update_self,Pinned.before _ le_rfl,
      unrestricted,Pinned.enabled]
    congr 2

theorem below {A : Pinned.Test} (h : ∀ l a b, A l a b → unrestricted l a b) :
    hits t k f V C A os ≤ 6895 := by
  refine le_trans ?_ (le_trans (equality t k f V C os).le (limit _ _))
  induction os with
  | nil => rfl
  | cons a l ih =>
    rw [hits,hits]
    refine Nat.add_le_add ih ?_
    split
    next ha => rw [ite_eq_left (h _ _ _ ha)]
    exact Nat.zero_le _

theorem all_locations {ι : Type} (P : ι → ℕ) (o : Op) (b : Book)
    (h : Pinned.passes os o P b) : unrestricted os o b := by
  obtain ⟨J,D,_,hh⟩ := h.1
  exact ⟨J,D,fun _ j _ => ⟨j,rfl⟩,hh⟩

theorem dynamic (m : ℕ) :
    hits t k f V C (Pinned.dynamic m) os ≤ 6895 := by
  apply below
  rintro l a b ⟨p,hp⟩
  exact all_locations l _ a b hp
end Circuit.Reserve
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
