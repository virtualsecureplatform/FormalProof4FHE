module
public import FormalProof4FHE.TFHE.PBSNibbleUniform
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
variable (c : Cipher) (W : SwitchMasks)

abbrev Directions := Stage → Direction
abbrev Steps := Stage → Vector

def seen (W : SwitchMasks) := Merge.maskOf (attach k W) c
def batch (D : Directions) (p : Steps) := ∑ i, move (D i) (p i)

theorem add (D : Directions) (p : Steps) (j : RoundIdx) :
    seen k c (W + batch D p) j = seen k c W j + ∑ i, coeff c (D i) * p i j := by
  suffices ∀ s : Finset Stage, seen k c (W + ∑ i ∈ s, move (D i) (p i)) j =
      seen k c W j + ∑ i ∈ s, coeff c (D i) * p i j from this _
  intro s
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,add_comm (move _ _),
      ←add_assoc]
    have he (V : SwitchMasks) :
        seen k c (V + move (D i) (p i)) j = seen k c V j + coeff c (D i) * p i j :=
      Minor.readout_add (secret k.1) k.2.2 k.2.1 c V _ _ _
    rw [he,ih]
    abel

theorem one (D : Directions) (p : Steps) (a : Stage)
    (ha : coeff c (D a) = 1) (h : ∀ i, i ≠ a → coeff c (D i) = 0) :
    seen k c (W + batch D p) = seen k c W + p a := by
  funext j
  rw [add,Finset.sum_eq_single a]
  · rw [ha,one_mul]
    rfl
  · exact fun i _ hi => by rw [h i hi,zero_mul]
  simp

theorem unchanged (D : Directions) (p : Steps) (h : ∀ i, coeff c (D i) = 0) :
    Merge.frame t (attach k (W + batch D p)) c = Merge.frame t (attach k W) c := by
  suffices ∀ s : Finset Stage, Merge.frame t (attach k
      (W + ∑ i ∈ s, move (D i) (p i))) c = Merge.frame t (attach k W) c from this _
  intro s
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,add_comm (move _ _),←add_assoc,←ih]
    let F := fun a : AddressData stock =>
      (((-nearest (a.body - a.correction.tdiv 2) 5 : ℤ) : Fin 2048),
        Transport.angles (fun j => (a.mask j : Z)))
    exact congrArg F (Direct.unchanged (withRing (secret k.1) k.2.1) (keyErrors k.2.2)
      c _ (D i) (p i) (h i))
end Circuit.Nibble
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
