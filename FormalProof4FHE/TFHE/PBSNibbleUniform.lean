module
public import FormalProof4FHE.TFHE.PBSNibbleGain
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

def vary (g : Stage → Z) (v : Vector) (r u : Draw) : Vector :=
  fun j => v j + ∑ i, g i * offset (r i) (u i) j

theorem injective (g : Stage → Z) (hg : ∀ i, scaled i (g i)) (v : Vector) (r : Draw) :
    Function.Injective (vary g v r) := by
  classical
  intro u w h
  funext i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    funext j
    let f := fun k => g k * (offset (r k) (u k) j - offset (r k) (w k) j)
    have he : ∑ k, f k = 0 := by
      have hx := add_left_cancel (show v j + _ = v j + _ from congrFun h j)
      simp only [f,mul_sub,Finset.sum_sub_distrib,hx,sub_self]
    rw [←Finset.add_sum_erase _ _ (Finset.mem_univ i)] at he
    have hd : (16:Z)^(i.val+1) ∣ f i := by
      rw [eq_neg_of_add_eq_zero_left he]
      apply dvd_neg.mpr
      refine Finset.dvd_sum fun k hk => ?_
      rcases lt_or_gt_of_ne (Finset.mem_erase.mp hk).1 with hlt|hgt
      · simp only [f,ih k hlt,sub_self,mul_zero,dvd_zero]
      exact dvd_mul_of_dvd_left (higher (i := i) hgt (hg k)) _
    obtain ⟨z,hz⟩ := hd
    exact cancel i (g i) (hg i) _ _ _ z hz

theorem card : Fintype.card Draw = Fintype.card Vector := by
  simp only [Draw,Stage,Block,Digit,RoundIdx,Vector,Z,Fintype.card_fun,Fintype.card_fin]
  rw [←pow_mul,mul_comm,pow_mul,show (16:ℕ)^4 = 65536 by decide]

theorem uniform (g : Stage → Z) (hg : ∀ i, scaled i (g i)) (v : Vector) (r : Draw)
    (f : Vector → ℝ) : (𝔼 u, f (vary g v r u)) = 𝔼 a, f a := by
  let e := Equiv.ofBijective (vary g v r)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨injective g hg v r,card⟩)
  exact Fintype.expect_equiv e _ f (fun _ => rfl)
end Circuit.Nibble
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
