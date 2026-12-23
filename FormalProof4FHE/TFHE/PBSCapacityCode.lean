module
public import FormalProof4FHE.TFHE.PBSCapacityStep
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Capacity
open Double Triple.Dormant Fiber

def distinguishes (cs : List Cipher) {α : Type} (f : α → Direction) :=
  ∀ i j, (∀ c ∈ cs, coeff c (f i) = coeff c (f j)) → i = j

theorem enlarge (c : Cipher) (cs : List Cipher) {α β : Type}
    (f : α → Direction) (hf : distinguishes cs f)
    (e : Direction) (v : β → Z) (he : ∀ x ∈ cs, coeff x e = 0)
    (hv : Function.Injective (fun i => v i * coeff c e)) :
    distinguishes (c::cs) (fun a : β × α => History.adjust (f a.2) e (v a.1)) := by
  rintro ⟨i,k⟩ ⟨j,l⟩ h
  have ht : k = l := by
    apply hf
    intro x hx
    have hh := h x (List.mem_cons_of_mem _ hx)
    simp only [linear,he x hx,mul_zero,add_zero] at hh
    exact hh
  subst l
  have hh := h c List.mem_cons_self
  simp only [linear] at hh
  have hu : i = j := hv (add_left_cancel hh)
  rw [hu]

theorem encoded (cs : List Cipher) :
    ∃ f : Fin (2^gain cs) → Direction, distinguishes cs f := by
  induction cs with
  | nil => exact ⟨fun _ => 0,fun _ _ _ => Subsingleton.elim (α := Fin 1) _ _⟩
  | cons c cs ih =>
    rw [gain,pow_add]
    obtain ⟨f,hf⟩ := ih
    obtain ⟨e,v,he,hv⟩ := multiple ⟨cs,c⟩
    let g := fun a : Fin (2^value ⟨cs,c⟩) × Fin (2^gain cs) =>
      History.adjust (f a.2) e (v a.1)
    refine ⟨g ∘ finProdFinEquiv.symm,?_⟩
    exact fun i j h => finProdFinEquiv.symm.injective
      (enlarge c cs f hf e v he hv _ _ h)

theorem information (cs : List Cipher) : gain cs ≤ 16 * capacity := by
  obtain ⟨f,hf⟩ := encoded cs
  have hi : Function.Injective f := fun i j h => hf i j (fun _ _ => by rw [h])
  have hc := Fintype.card_le_of_injective f hi
  simp only [Direction,Suffix,Z,Fintype.card_fun,Fintype.card_fin,
    show 65536 = 2^16 by decide,← pow_mul] at hc
  have hh := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hc
  unfold capacity
  exact hh.trans_eq (by ring)

end Circuit.Capacity
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
