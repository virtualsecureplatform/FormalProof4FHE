module
public import FormalProof4FHE.TFHE.PBSMixedCountRotate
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

def input (a : C) (i : Fin r) := point (a*W i)

theorem transfer {M : ℕ} (a : C) (ha : odd a) (hf : fibres (mark ∘ W) M) :
    fibres (Letters.letter ∘ input W a) M := by
  have he (t : Fin r → Alphabet) :
      disp (Letters.letter ∘ input W a) t = lift a (disp (mark ∘ W) t) := by
    simp only [disp,Function.comp_apply,input,turn,map_sum]
  exact ShuffleSum.compress _ _ hf fun x y h =>
    faithful a ha (((he x).symm.trans h).trans (he y))


theorem list (a : C) (L : List C) :
    List.ofFn (input L.get a) = L.map (fun b => point (a*b)) := by
  have he := List.map_ofFn (g:=fun b => point (a*b)) (f:=L.get)
  rw [List.ofFn_get] at he
  exact he.symm

theorem at_large (z : Pos) (L : List C) (hl : L.length = 16)
    (hL : ∀ b ∈ L, large b) :
    paths (List.replicate 16 1 ++ L) z ≤ 46356162580665324 := by
  apply mixed L z 8 3 hl
  intro b hb
  rw [exact_value b (by decide) (by decide)]
  exact all _ (hL _ hb)

theorem at_third (z : Pos) (b : C) (hb : b = 3 ∨ b = 61) :
    paths (List.replicate 8 1 ++ List.replicate 22 b) z ≤ 3101131736356392 := by
  apply double z 4 11 b
  rw [exact_value b (by decide) (by decide)]
  rcases hb with rfl|rfl
  · exact third.1
  exact third.2

theorem at_inverse (z : Pos) (b : C) (hb : b = 21 ∨ b = 43) :
    paths (List.replicate 22 1 ++ List.replicate 8 b) z ≤ 3101131736356392 := by
  apply double z 11 4 b
  rw [exact_value b (by decide) (by decide)]
  rcases hb with rfl|rfl
  · exact inverse.1
  exact inverse.2
end Circuit.MixedCount
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
