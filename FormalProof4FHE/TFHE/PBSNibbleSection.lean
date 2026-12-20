module
public import FormalProof4FHE.TFHE.PBSNibbleBasis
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

def touches (b : Book) (n : ℕ) (j : Option ℕ) (d : Direction) :=
  (∀ l, j = some l → l < n) ∧
    ∀ l, l < n → coeff (b.log l) d = if j = some l then 1 else 0

theorem unit_exists (h : full b.log n) (ha : active X) :
    ∃ j d, touches b n j d ∧ IsUnit (coeff X d) := by
  by_cases he : ∀ j, j < n → ∀ d, influence b.log n j d → red (coeff X d) = 0
  · obtain ⟨d,_,hd⟩ := Minor.unit X ha
    obtain ⟨e,hs,hx⟩ := remove b n o h he d Finset.univ
    refine ⟨none,e,⟨by simp,fun l hl => ?_⟩,red_unit _ ?_⟩
    · simpa only [reduceCtorEq,ite_false] using hs ⟨l,hl⟩ (Finset.mem_univ _)
    rw [hx,hd,map_one]
    decide
  push Not at he
  obtain ⟨j,hj,d,hd,he⟩ := he
  refine ⟨some j,d,⟨?_,?_⟩,red_unit _ he⟩
  · exact fun l hl => Option.some.inj hl ▸ hj
  intro l hl
  simpa only [Option.some.injEq] using hd l hl

def single (j : Option ℕ) : Sites := fun i => if i = 0 then j else none

def combine (d e : Direction) : Directions := fun i =>
  if i = 0 then d else History.adjust 0 e (16^(i.val-1))

theorem coefficient (c : Cipher) (d e : Direction) (i : Stage) (hi : i ≠ 0) :
    coeff c (combine d e i) = 16^(i.val-1)*coeff c e := by
  rw [combine,ite_eq_right hi,History.linear,Minor.zero,zero_add]

theorem gain (d e : Direction) (hd : IsUnit (coeff X d)) (he : coeff X e = 16) :
    ∀ i, scaled i (coeff X (combine d e i)) := by
  intro i
  by_cases hi : i = 0
  · exact ⟨_,hd,by simp [hi,combine]⟩
  have hn : i.val ≠ 0 := fun h => hi (Fin.ext h)
  refine ⟨1,isUnit_one,?_⟩
  rw [coefficient _ _ _ i hi,he,←pow_succ,show i.val-1+1=i.val by omega,mul_one]
end Circuit.Nibble
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
