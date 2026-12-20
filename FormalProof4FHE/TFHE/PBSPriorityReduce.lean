module
public import FormalProof4FHE.TFHE.PBSBandsConsumers
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Priority
open Double Triple.Dormant Fiber
open Pivot (Site Col Slot col)
open Signed (Fingerprint marks fourLinear)

def upper (j : Site) : Col := (j,⟨1,by decide⟩)
def lower (j : Site) : Col := (j,⟨0,by decide⟩)

/-- Eliminate unit coefficients in the magnitude-two columns first.
The remaining requests stay in the original experiment. -/
structure Table where
  chosen : Finset Site
  used : List Cipher
  left : List Cipher
  basis : Col → Direction

def Table.stuck (r : Table) (x : Cipher) :=
  ∀ j, bitRow x (r.basis (upper j)) = 0

def Table.valid (r : Table) (cs : List Cipher) :=
  r.chosen.card ≤ r.used.length ∧ r.used.length + r.left.length = cs.length ∧
  (∀ c ∈ cs, c ∈ r.used ∨ c ∈ r.left) ∧
  (∀ i, nullOn r.used (r.basis i)) ∧
  (∀ f, fourLinear f → (∀ j ∈ r.chosen, f (col (upper j)) = 0) →
    ∀ i, f (r.basis i) = f (col i))

def Table.take (r : Table) (x : Cipher) (j : Site) (u : Z) : Table where
  chosen := insert j r.chosen
  used := x::r.used
  left := r.left
  basis := fun i => History.adjust (r.basis i) (r.basis (upper j)) (-(coeff x (r.basis i))*u)

theorem pivot {r : Table} {cs : List Cipher} (x : Cipher) (h : r.valid cs)
    (j : Site) (u : Z) (hu : u * coeff x (r.basis (upper j)) = 1) :
    (r.take x j u).valid (x::cs) := by
  obtain ⟨hs,hl,hm,hz,hf⟩ := h
  refine ⟨(Finset.card_insert_le _ _).trans (Nat.succ_le_succ hs),?_,?_,?_,?_⟩
  · simp only [Table.take,List.length_cons]
    omega
  · intro y hy
    rcases List.mem_cons.mp hy with rfl|hy
    · exact Or.inl (List.mem_cons_self ..)
    exact (hm _ hy).imp_left (List.mem_cons_of_mem _)
  · intro i
    simp only [Table.take,nullOn,List.forall_mem_cons]
    exact ⟨by rw [linear,mul_assoc,hu,mul_one,add_neg_cancel],
      adjust_null (hz _) (hz _) _⟩
  intro f ha hb i
  have hv := hf f ha (fun a hh => hb a (Finset.mem_insert_of_mem hh))
  unfold fourLinear at ha
  simp only [Table.take,ha,hv,hb j (Finset.mem_insert_self _ _),mul_zero,add_zero]

def Table.skip (r : Table) (x : Cipher) : Table := { r with left := x::r.left }

theorem skip_ok {r : Table} {cs : List Cipher} (x : Cipher) (h : r.valid cs) :
    (r.skip x).valid (x::cs) := by
  obtain ⟨hs,hl,hm,hz,hf⟩ := h
  refine ⟨hs,by simp [Table.skip,←hl,Nat.add_assoc],?_,hz,hf⟩
  intro y hy
  rcases List.mem_cons.mp hy with rfl|hy
  · exact Or.inr (List.mem_cons_self ..)
  exact (hm _ hy).imp_right (List.mem_cons_of_mem _)

open scoped Classical in
theorem advance (r : Table) (x : Cipher) :
    ∃ r' : Table, r'.used.length = r.used.length + (if r.stuck x then 0 else 1) ∧
      ∀ cs, r.valid cs → r'.valid (x::cs) := by
  classical
  by_cases h : r.stuck x
  · exact ⟨r.skip x,by simp [h,Table.skip],fun _ => skip_ok _⟩
  rw [ite_eq_right h]
  unfold Table.stuck at h
  push Not at h
  obtain ⟨j,hj⟩ := h
  obtain ⟨u,hu⟩ := (red_unit _ hj).exists_left_inv
  exact ⟨r.take x j u,rfl,fun _ h => pivot _ h _ _ hu⟩

def reduce : List Cipher → Table
  | [] => ⟨∅,[],[],col⟩
  | x::cs => (advance (reduce cs) x).choose

theorem valid (cs : List Cipher) : (reduce cs).valid cs := by
  induction cs with
  | nil => exact ⟨le_rfl,rfl,by simp,by simp [reduce,nullOn],fun _ _ _ _ => rfl⟩
  | cons x cs ih => exact (advance (reduce cs) x).choose_spec.2 cs ih

def height (cs : List Cipher) := (reduce cs).used.length

open scoped Classical in
theorem progress (x : Cipher) (cs : List Cipher) :
    height (x::cs) = height cs + if (reduce cs).stuck x then 0 else 1 :=
  (advance (reduce cs) x).choose_spec.1
end Circuit.Priority
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
