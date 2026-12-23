module
public import FormalProof4FHE.TFHE.PBSReserveSurvivor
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

def distinct {A : Type} (f : A → Direction) :=
  ∀ i j, (∀ l, l < n → coeff (L l) (f i) = coeff (L l) (f j)) → i = j

def code (a : ℕ) := ∃ f : Fin (16^a) → Direction, distinct L n f

theorem extend {a b : ℕ} (ha : code L n a)
    (v : Fin (16^b) → Z) (e : Direction) (hs : Nibble.silent L n e)
    (hv : Function.Injective fun i => v i * coeff (L n) e) :
    code L (n+1) (a+b) := by
  obtain ⟨f,hf⟩ := ha
  let g := fun i : Fin (16^a) × Fin (16^b) => History.adjust (f i.1) e (v i.2)
  have hh : distinct L (n+1) g := by
    rintro ⟨i,j⟩ ⟨k,l⟩ h
    have he : i = k := by
      refine hf i k fun m hm => ?_
      simpa only [g,History.linear,hs m hm,mul_zero,add_zero] using h m (Nat.lt_succ_of_lt hm)
    subst k
    have ht := h n (Nat.lt_succ_self n)
    simp only [g,History.linear] at ht
    exact Prod.ext rfl (hv (add_left_cancel ht))
  rw [code,pow_add]
  exact ⟨g ∘ finProdFinEquiv.symm,fun i j h =>
    finProdFinEquiv.symm.injective (hh _ _ h)⟩

theorem keep {a : ℕ} (ha : code L n a) : code L (n+1) a := by
  obtain ⟨f,hf⟩ := ha
  exact ⟨f,fun i j h => hf i j fun l hl => h l (Nat.lt_succ_of_lt hl)⟩

theorem inject {i : Nibble.Stage} {x : Z} (h : scaled i x) :
    Function.Injective (fun a : Fin (16^(4-i.val)) => (a.val:Z) * x) := by
  obtain ⟨u,hu,rfl⟩ := h
  obtain ⟨v,hv⟩ := hu.exists_right_inv
  intro a b he
  have h₁ := congrArg (· * v) he
  simp only [mul_assoc,hv,mul_one] at h₁
  have h₂ := congrArg Fin.val h₁
  apply Fin.ext
  have ha := a.isLt
  have hb := b.isLt
  fin_cases i <;> norm_num [Fin.val_mul,Fin.val_natCast] at ha hb h₂ <;> omega

theorem scaled_step {a : ℕ} (ha : code L n a) (i : Nibble.Stage) (e : Direction)
    (hs : Nibble.silent L n e) (h : scaled i (coeff (L n) e)) :
    code L (n+1) (a+(4-i.val)) :=
  extend L n ha (fun a => a.val) e hs (inject h)
end Circuit.Reserve
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
