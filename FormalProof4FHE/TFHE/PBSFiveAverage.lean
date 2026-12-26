module
public import FormalProof4FHE.TFHE.PBSFiveInput
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Five
open Double Four Triple.Dormant

variable (k : Secret) (bits : Fin 1 → Bool) (e : Fin 1 → Word)
  (t : Twiddles) (r : RowWords) (u v w x : Vector) (R : RingTape)
local notation "s" => secret k
local notation "A" => (fun i => Double.result s t r u i R)
local notation "B" => (fun i => Double.result s t r v i R)
local notation "C" => (fun i => Double.result s t r w i R)
local notation "D" => (fun i => Double.result s t r x i R)

def possible5 (m : MasksIn 1) :=
  ∃ i j l n, depends5 (firstQuery k bits e m) (A i) (B j) (C l) (D n)

def usingInput (m : MasksIn 1) :=
  ∃ L : Menu × Factors, via (firstQuery k bits e m) (A L.1.1)
    (B L.1.2.1) (C L.1.2.2.1) (D L.1.2.2.2) L.2

theorem using_input_bound : (𝔼 m, flag (usingInput k bits e t r u v w x R m)) ≤ 1/2^72 := by
  refine (sum_bound (fun L : Menu × Factors => fun m =>
    via (firstQuery k bits e m) (A L.1.1) (B L.1.2.1) (C L.1.2.2.1)
      (D L.1.2.2.2) L.2) (fun L => via5_bound k bits e _ _ _ _ _)).trans ?_
  norm_num [Menu,Factors,Fintype.card_prod,Oct,ZMod.card]

theorem union_nine {a b c d e f g h i : Prop} :
    flag (a ∨ b ∨ c ∨ d ∨ e ∨ f ∨ g ∨ h ∨ i) ≤
      flag a + flag b + flag c + flag d + flag e + flag f + flag g + flag h + flag i := by
  simp only [add_assoc]
  iterate 7
    refine (flag_union id).trans (add_le_add_right ?_ _)
  exact flag_union id

theorem branches (m : MasksIn 1) (hp : possible5 k bits e t r u v w x R m) :
    anySparse s t r u R ∨
    anySparse s t r v R ∨
    anySparse s t r w R ∨
    anySparse s t r x R ∨
    anyPair s t r u x R ∨
    anyPair s t r v x R ∨
    anyPair s t r w x R ∨
    anyOdd s t r u v w x R ∨
    usingInput k bits e t r u v w x R m := by
  obtain ⟨i,j,l,n,h⟩ := hp
  rcases h with h|h|h|h|h|h|h|⟨a,h⟩|⟨q,h⟩
  · left;exact ⟨i,h⟩
  · right;left;exact ⟨j,h⟩
  · right;right;left;exact ⟨l,h⟩
  · right;right;right;left;exact ⟨n,h⟩
  · right;right;right;right;left;exact ⟨i,n,h⟩
  · right;right;right;right;right;left;exact ⟨j,n,h⟩
  · right;right;right;right;right;right;left;exact ⟨l,n,h⟩
  · right;right;right;right;right;right;right;right;exact ⟨((i,j,l,n),a),h⟩
  · right;right;right;right;right;right;right;left;exact ⟨((i,j,l,n),q),h⟩

theorem average :
    (𝔼 m, flag (possible5 k bits e t r u v w x R m)) ≤
    flag (anySparse s t r u R) +
    flag (anySparse s t r v R) +
    flag (anySparse s t r w R) +
    flag (anySparse s t r x R) +
    flag (anyPair s t r u x R) +
    flag (anyPair s t r v x R) +
    flag (anyPair s t r w x R) +
    flag (anyOdd s t r u v w x R) + 1/2^72 := by
  refine le_trans ?_ (add_le_add_right (using_input_bound k bits e t r u v w x R) _)
  rw [← Fintype.expect_const (ι := MasksIn 1) (a := _ + flag (anyOdd s t r u v w x R)),
    ← Finset.expect_add_distrib]
  exact Finset.expect_le_expect fun m _ =>
    (monoFlag (branches k bits e t r u v w x R m)).trans union_nine

end Circuit.Five
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
