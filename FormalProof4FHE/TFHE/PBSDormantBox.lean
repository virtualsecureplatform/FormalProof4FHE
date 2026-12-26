module
public import FormalProof4FHE.TFHE.PBSAdaptiveFinal
public import FormalProof4FHE.TFHE.PBSTripleSilent
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected
open scoped BigOperators Fin.CommRing
noncomputable section

namespace Triple
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096
namespace Dormant

def small (b x : ℤ) := ∃ t : ℤ, |t| ≤ b ∧ x ≡ t [ZMOD 2^32]

def coord (i : Fin 8) : Index := ⟨i.val+1,by omega⟩

def box (b : ℤ) (x : Poly) := ∀ i, small b (x (coord i))

variable {α : Type} [Fintype α]
theorem unique_average (p : α → Prop) (h : ∀ x y, p x → p y → x = y)
    (hc : 2^80 ≤ Fintype.card α) :
    (𝔼 x, flag (p x)) ≤ 1 / 2^80 := by
  classical
  have hs : (∑ x, flag (p x)) ≤ 1 := by
    by_cases hp : ∃ x, p x
    · obtain ⟨x,hx⟩ := hp
      rw [Finset.sum_eq_single x, flag_true hx]
      · intro y _ hy
        exact flag_false fun hpy => hy (h y x hpy hx)
      · simp
    · simp [flag_false (not_exists.mp hp _)]
  rw [Fintype.expect_eq_sum_div_card]
  exact div_le_div₀ (by norm_num) hs (by norm_num) (by exact_mod_cast hc)

def displace (y : Fin 8 → Fin 1024) : Poly := fun j =>
  32768 * (y ⟨(j.val-1)%8,by omega⟩).val

theorem at_coord (y : Fin 8 → Fin 1024) (i : Fin 8) :
    displace y (coord i) = 32768 * (y i).val := by
  have h : (⟨((coord i).val-1)%8,by omega⟩ : Fin 8) = i := by
    apply Fin.ext
    simp [coord,Nat.mod_eq_of_lt i.isLt]
  rw [displace,h]

theorem box_bound [Nonempty α] {f : α → Poly} (h : Spreads f)
    {b : ℤ} (hb : b ≤ 200000) :
    (𝔼 a, flag (box b (f a))) ≤ 1 / 2^80 := by
  obtain ⟨g,hg⟩ := h
  choose e he using fun y => hg (displace y)
  apply perm_bound _ e
  intro a
  apply unique_average
  · intro y z hy hz
    funext i
    apply Fin.ext
    obtain ⟨δ,hδ,hv⟩ := he y a (coord i)
    obtain ⟨ε,hε,hw⟩ := he z a (coord i)
    obtain ⟨t,ht,hu⟩ := hy i
    obtain ⟨v,hq,hp⟩ := hz i
    have h1 := hv.symm.trans hu
    have h2 := hw.symm.trans hp
    rw [abs_le] at hδ hε ht hq
    norm_num [Int.ModEq,at_coord] at h1 h2
    omega
  · rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
    decide

theorem mul_add_left (d e u : Poly) :
    mulPoly (d+e) u = mulPoly d u + mulPoly e u := by
  funext i
  simp only [mulPoly_apply,convolution,Pi.add_apply,add_mul,Finset.sum_add_distrib]

def cancel (p q : Trial) (i : RoundIdx) (x y : Stored) :=
  ∀ z, digits p.addr i x z + digits q.addr i y z = 0

variable (p q : Trial) (i : RoundIdx) (x y : Stored)

theorem spread_pair (h : ¬ cancel p q i x y) :
    Spreads (fun W => p.step i x W false + q.step i y W false) := by
  have he : ∃ z j, (digits p.addr i x z + digits q.addr i y z) j ≠ 0 := by
    by_contra! hn
    exact h (fun z => funext (hn z))
  obtain ⟨z,j,hj⟩ := he
  have bound (a : AddressData stock) (old : Stored) : |digits a i old z j| ≤ 32 := by
    have hu := digits_small a i old z j
    rw [show maxDigit stock = 32 by decide +kernel] at hu
    exact_mod_cast hu
  have hb : |(digits p.addr i x z + digits q.addr i y z) j| ≤ 64 := by
    rw [Pi.add_apply,abs_le]; have := abs_le.mp (bound p.addr x); have := abs_le.mp (bound q.addr y); omega
  refine ⟨fun W => ideal p.addr i x W + ideal q.addr i y W,fun target => ?_⟩
  obtain ⟨u,hu⟩ := pair_image _ _ hj hb target
  rw [mul_add_left] at hu
  refine ⟨moveRow z u,fun W k => ?_⟩
  obtain ⟨e,he,ce⟩ := advance_mask p.t p.s p.x p.addr i x (moveRow z u W)
  obtain ⟨f,hf,cf⟩ := advance_mask q.t q.s q.x q.addr i y (moveRow z u W)
  refine ⟨e k+f k,by rw [abs_le]; have := abs_le.mp (he k); have := abs_le.mp (hf k); omega,?_⟩
  refine ((ce k).add (cf k)).trans ?_
  simp only [Pi.add_apply]
  rw [add_add_add_comm]
  apply Int.ModEq.add_right
  refine ((move_ideal p.addr i x z u W k).add (move_ideal q.addr i y z u W k)).trans ?_
  simp only [Pi.add_apply]
  rw [add_add_add_comm]
  exact (hu k).add_left _
end Dormant
end Triple
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct
