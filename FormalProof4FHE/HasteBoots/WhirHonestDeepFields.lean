module
public import FormalProof4FHE.HasteBoots.WhirHonestSampledDeep

@[expose] public section
/-! Exact conditions for the two DEEP fields in arithmetic completeness.
A fitted tail does not by itself witness agreement with a codeword. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestDeepFields
open WhirGoldFour (K)
open WhirJointSource (Values up)
open WhirJointList (Bundle)
open WhirHonestDeep (Compatible line deep)
open WhirHonestCodeword (Bounded Slots)
open WhirStageWire (Batch)
open Polynomial
noncomputable section

variable {r t : ℕ} (rows : Values r) (y : Batch r t)

def Fits := ∀ i, Compatible 18 (up rows i) y.alpha (y.deep i)
def Regular := (∀ l, y.alpha l ≠ 0) ∧ y.alpha 0 ≠ y.alpha 1

def fitted : Bundle r := fun i => line 18 (up rows i) y.alpha (y.deep i)

theorem linear (i : Fin r) : (fitted rows y i).natDegree ≤ 1 := by
  unfold fitted line
  refine natDegree_add_le _ _ |>.trans (max_le ?_ (natDegree_mul_le.trans ?_))
  · simp
  · rw [natDegree_C,Nat.add_zero]
    exact (natDegree_sub_le _ _).trans (by simp)

theorem bounded : Bounded (fitted rows y) :=
  fun i => (linear rows y i).trans_lt (by decide)

theorem regular (h : Regular y) : Fits rows y :=
  fun _ => ⟨fun l e => (h.1 l e).elim,fun e => (h.2 e).elim⟩

theorem realize (ok : Fits rows y) : y.deep = deep 18 y.alpha rows (fitted rows y) := by
  funext i l
  rw [← WhirHonestDeep.computed]
  exact (WhirHonestDeep.interpolate _ _ _ _ (ok i) l).symm

theorem necessary (z : Bundle r) (ok : y.deep = deep 18 y.alpha rows z) : Fits rows y := by
  intro i
  apply (WhirHonestDeep.criterion _ _ _ _).mp
  refine ⟨z i,fun l => ?_⟩
  rw [ok]
  exact WhirHonestDeep.computed _ _ _ _ _ _

theorem exact_fields :
    (∃ z, Bounded z ∧ y.deep = deep 18 y.alpha rows z) ↔ Fits rows y :=
  ⟨fun ⟨z,_,ok⟩ => necessary rows y z ok,
    fun ok => ⟨_,bounded rows y,realize rows y ok⟩⟩

theorem from_symbols (slots : Slots)
    (h : y.deep = WhirHonestSampledDeep.compute slots rows y.word y.alpha) : Fits rows y :=
  necessary rows y _ (h.trans (WhirHonestSampledDeep.computed slots rows y.word y.alpha))

theorem conflict :
    ¬ Fits rows y ↔
      (∃ i l, y.alpha l = 0 ∧ y.deep i l ≠ WhirCosetEvaluation.value 18 (up rows i) 0) ∨
      (y.alpha 0 = y.alpha 1 ∧ ∃ i, y.deep i 0 ≠ y.deep i 1) := by
  constructor
  · intro bad
    by_cases zero : ∃ i l, y.alpha l = 0 ∧
        y.deep i l ≠ WhirCosetEvaluation.value 18 (up rows i) 0
    · exact Or.inl zero
    right
    by_contra no
    exact bad fun i =>
      ⟨fun l e => Classical.byContradiction fun h => zero ⟨i,l,e,h⟩,
       fun e => Classical.byContradiction fun h => no ⟨e,i,h⟩⟩
  · rintro (⟨i,l,e,h⟩|⟨e,i,h⟩) ok
    · exact h ((ok i).1 l e)
    · exact h ((ok i).2 e)

end
end FormalProof4FHE.HasteBoots.WhirHonestDeepFields
