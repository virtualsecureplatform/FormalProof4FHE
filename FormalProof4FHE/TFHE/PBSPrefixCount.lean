module
public import FormalProof4FHE.TFHE.PBSPrefixLast
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Prefix
open Double Triple.Dormant Transcript
open scoped Classical
variable {n : ℕ} (cs : Fin n → Cipher) (j : Fin n)
set_option exponentiation.threshold 18000

open Harmonic (Tuple requests dot residual)
variable (p : ℕ) (k l : Tuple n)

def endCode {r : ℕ} (c : Z → Fin r) (i : Fin (n-p)) := c (k ⟨p+i.val,by omega⟩)

theorem bound (hf : full cs p) (A : Finset (Tuple n))
    (ha : A ⊆ Harmonic.residual (requests cs)) {r : ℕ} (c : Z → Fin r)
    (hc : ∀ k ∈ A, ∀ l ∈ A, ∀ i, c (k i) = c (l i) → k i = l i) :
    A.card ≤ r^(n-p) := by
  let g : ↥A → Fin (n-p) → Fin r := fun z => endCode p z.val c
  have hg : Function.Injective g := by
    intro x y he
    apply Subtype.ext
    refine suffix cs p x.val y.val hf (ha x.property) (ha y.property) fun i hi =>
      hc _ x.property _ y.property _ ?_
    let j : Fin (n-p) := ⟨i.val-p,by omega⟩
    have ht : p+j.val < n := by unfold j;simp;omega
    have hh : (⟨p+j.val,ht⟩ : Fin n) = i := Fin.ext (Nat.add_sub_of_le hi)
    have hh' : c (x.val ⟨p+j.val,ht⟩) = c (y.val ⟨p+j.val,ht⟩) := congrFun he j
    rwa [hh] at hh'
  simpa only [Fintype.card_coe,Fintype.card_fun,Fintype.card_fin] using
    Fintype.card_le_of_injective g hg

theorem total (hf : full cs p) :
    (Harmonic.residual (requests cs)).card ≤ 65536^(n-p) :=
  bound cs p hf _ (Finset.Subset.refl _) id (fun _ _ _ _ _ h => h)
end Circuit.Prefix
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
