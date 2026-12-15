module
public import FormalProof4FHE.HasteBoots.WhirHonestPrelude
public import Mathlib.LinearAlgebra.Lagrange

@[expose] public section
/-! Recover the degree-bounded mask from 228 symbols of a main-domain
word when the source row is known. No hypothesis on the DEEP points. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestCodeword
open WhirGoldFour (K)
open WhirJointSource (Values up)
open WhirJointList (Bundle encoded)
open WhirDomain (domain)
open WhirCosetEvaluation (value)
open Polynomial Finset
noncomputable section

abbrev Slots := Fin 228 ↪ Fin (2^20)
abbrev Word (r : ℕ) := Fin r → Fin (2^20) → K

def initial : Slots := Fin.castLEEmb (by decide)

theorem nonzero (i : Fin (2^20)) : domain 20 i ≠ 0 := by
  rw [domain,WhirDomain.points,WhirDomain.shrink_eq]
  exact (map_ne_zero_iff _ (algebraMap NativeFields.Goldilocks K).injective).mpr
    (pow_ne_zero _ (pow_ne_zero _ (NativeNTTRoots.goldilocksTop_primitive.ne_zero (by decide))))

variable {r : ℕ} (slots : Slots) (rows : Values r) (ys : Word r) (z : Bundle r)

def node (j : Fin 228) := domain 20 (slots j)

theorem distinct : Function.Injective (node slots) :=
  (WhirDomain.domain_injective (b := 20) (by decide)).comp slots.injective

def residual (i : Fin r) (j : Fin 228) :=
  (ys i (slots j) - value 18 (up rows i) (node slots j)) / (node slots j)^(2^18)

def tails : Bundle r :=
  fun i => Lagrange.interpolate univ (node slots) (residual slots rows ys i)

def word : Word r := fun i j => (encoded 18 (up rows) z i).eval (domain 20 j)

def Bounded := ∀ i, (z i).natDegree < 228

theorem degree : Bounded (tails slots rows ys) := by
  intro i
  by_cases h : tails slots rows ys i = 0
  · rw [h,natDegree_zero]; decide
  apply (natDegree_lt_iff_degree_lt h).mpr
  unfold tails
  simpa only [card_univ,Fintype.card_fin] using
    Lagrange.degree_interpolate_lt (residual slots rows ys i) (distinct slots).injOn
      (s := univ)

theorem evaluate (i : Fin r) (j : Fin (2^20)) :
    word rows z i j = value 18 (up rows i) (domain 20 j) +
      (domain 20 j)^(2^18) * (z i).eval (domain 20 j) :=
  (WhirHonestDeep.computed 18 (fun _ => domain 20 j) rows z i 0).symm

theorem fits (i : Fin r) (j : Fin 228) :
    word rows (tails slots rows ys) i (slots j) = ys i (slots j) := by
  rw [evaluate]
  change value 18 (up rows i) (node slots j) + (node slots j)^(2^18) *
    (Lagrange.interpolate univ (node slots) (residual slots rows ys i)).eval (node slots j) = _
  rw [Lagrange.eval_interpolate_at_node _ (distinct slots).injOn (mem_univ j),
    residual,node,mul_div_cancel₀ _ (pow_ne_zero _ (nonzero (slots j))),add_sub_cancel]

theorem recover (bound : Bounded z)
    (matchesAt : ∀ i j, word rows z i (slots j) = ys i (slots j)) :
    tails slots rows ys = z := by
  funext i
  symm
  apply Lagrange.eq_interpolate_of_eval_eq _ (distinct slots).injOn
  · rw [card_univ,Fintype.card_fin]
    exact degree_le_natDegree.trans_lt (by exact_mod_cast bound i)
  · intro j _
    rw [residual,← matchesAt,evaluate,node,add_sub_cancel_left]
    exact (mul_div_cancel_left₀ _ (pow_ne_zero _ (nonzero (slots j)))).symm

theorem exact_word :
    (∃ t, Bounded t ∧ word rows t = ys) ↔ word rows (tails slots rows ys) = ys := by
  constructor
  · rintro ⟨t,bd,eq⟩
    rw [recover slots rows ys t bd (by rw [eq]; intros; rfl),eq]
  · exact fun eq => ⟨_,degree slots rows ys,eq⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestCodeword
