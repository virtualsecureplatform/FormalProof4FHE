module
public import FormalProof4FHE.HasteBoots.WhirHonestCodeword

@[expose] public section
/-! Compute DEEP values directly from source rows and selected symbols.
The same tail must fit the observations and both evaluations. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestSampledDeep
open WhirGoldFour (K)
open WhirJointSource (Values up)
open WhirJointList (Bundle)
open WhirCosetEvaluation (value)
open WhirHonestCodeword
open WhirHonestDeep (deep)
open Polynomial Finset
noncomputable section

variable {r : ℕ} (slots : Slots) (rows : Values r) (ys : Word r) (alpha : Fin 2 → K)

def compute (i : Fin r) (l : Fin 2) :=
  value 18 (up rows i) (alpha l) + (alpha l)^(2^18) *
    ∑ j, residual slots rows ys i j * (Lagrange.basis univ (node slots) j).eval (alpha l)

theorem computed : compute slots rows ys alpha = deep 18 alpha rows (tails slots rows ys) := by
  funext i l
  rw [← WhirHonestDeep.computed]
  simp only [compute,tails,Lagrange.interpolate_apply,eval_finsetSum,eval_mul,eval_C]

theorem at_node (i : Fin r) (l : Fin 2) (j : Fin 228) (eq : alpha l = node slots j) :
    compute slots rows ys alpha i l = ys i (slots j) := by
  rw [computed,deep,eq]
  exact fits slots rows ys i j

theorem compatible (i : Fin r) :
    WhirHonestDeep.Compatible 18 (up rows i) alpha (compute slots rows ys alpha i) := by
  apply (WhirHonestDeep.criterion _ _ _ _).mp
  refine ⟨tails slots rows ys i,fun l => ?_⟩
  rw [computed]
  exact WhirHonestDeep.computed _ _ _ _ _ _

theorem encoded (z : Bundle r) (bound : Bounded z) :
    compute slots rows (word rows z) alpha = deep 18 alpha rows z := by
  rw [computed,recover slots rows _ z bound (fun _ _ => rfl)]

theorem independent (other : Slots) (valid : ∃ z, Bounded z ∧ word rows z = ys) :
    compute slots rows ys alpha = compute other rows ys alpha := by
  obtain ⟨z,bd,rfl⟩ := valid
  rw [encoded slots rows alpha z bd,encoded other rows alpha z bd]

variable (observed : Fin r → Fin 2 → K)

theorem criterion :
    (∃ z, Bounded z ∧ (∀ i j, word rows z i (slots j) = ys i (slots j)) ∧
       observed = deep 18 alpha rows z) ↔ observed = compute slots rows ys alpha := by
  rw [computed]
  constructor
  · rintro ⟨z,bd,matchAt,h⟩
    rw [recover slots rows ys z bd matchAt,h]
  · exact fun h => ⟨_,degree slots rows ys,fits slots rows ys,h⟩

theorem full :
    (∃ z, Bounded z ∧ word rows z = ys ∧ observed = deep 18 alpha rows z) ↔
      word rows (tails slots rows ys) = ys ∧ observed = compute slots rows ys alpha := by
  constructor
  · rintro ⟨z,bd,rfl,h⟩
    exact ⟨(exact_word _ _ _).mp ⟨z,bd,rfl⟩,by rw [encoded _ _ _ z bd,h]⟩
  · rintro ⟨eq,h⟩
    exact ⟨_,degree slots rows ys,eq,h.trans (computed slots rows ys alpha)⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestSampledDeep
