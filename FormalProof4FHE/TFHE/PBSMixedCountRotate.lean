module
public import FormalProof4FHE.TFHE.PBSMixedCountExact
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.MixedCount
open Double Triple.Dormant Transcript Harmonic
open scoped Classical
open ShuffleSum (preimage disp fibres)
open Letters (Alphabet)

variable {r : ℕ} (W : Fin r → C)

def point (a : C) : Z := ⟨1024*a.val,by omega⟩
def odd (a : C) := a.val % 2 = 1

theorem coords (a b : C) : point (a+b) = point a + point b :=
  (by decide +kernel : ∀ a b : C, point (a+b) = point a + point b) a b

theorem inject : Function.Injective point := by
  intro a b h
  have hh : 1024*a.val = 1024*b.val := congrArg Fin.val h
  exact Fin.ext (by omega)

theorem undo (a : C) (h : odd a) : ∃ b : C, a*b = 1 :=
  (by decide +kernel : ∀ a : C, a.val % 2 = 1 → ∃ b : C, a*b = 1) a h

def lift (a : C) : C × C →+ Letters.WordPair where
  toFun v := (point (a*v.1), point (a*v.2))
  map_zero' := by simp [show point 0 = 0 from rfl]
  map_add' x y := by ext <;> simp [mul_add,coords]

theorem faithful (a : C) (ha : odd a) : Function.Injective (lift a) := by
  obtain ⟨b,hb⟩ := undo a ha
  have hi : Function.Injective (fun i => point (a*i)) := by
    intro x y h
    have he : a*x = a*y := inject h
    rw [←one_mul x,←one_mul y,←hb,mul_comm a b,mul_assoc,mul_assoc,he]
  intro x y h
  exact Prod.ext (hi (congrArg Prod.fst h)) (hi (congrArg Prod.snd h))

theorem turn (a b : C) (i : Alphabet) :
    Letters.letter (point (a*b)) i = lift a (mark b i) :=
  (by decide +kernel :
    ∀ a b : C, ∀ i : Alphabet, Letters.letter (point (a*b)) i = lift a (mark b i)) a b i
end Circuit.MixedCount
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
