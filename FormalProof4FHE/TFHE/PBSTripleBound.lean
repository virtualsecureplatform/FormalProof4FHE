module
public import FormalProof4FHE.TFHE.PBSTripleCircuit
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected
open scoped BigOperators Fin.CommRing
noncomputable section

namespace Triple
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096
variable (t : Twiddles) (reuse i j k l : Bool) (v : Sample)

def unaccounted :=
  parentFail t reuse i j k l v ∧ FitsKey joint (setup v.1.1) ∧ ¬ paid t reuse i j k l v

theorem pending (h : unaccounted t reuse i j k l v) (x : Tape stock)
    (hx : x none = 0) (hr : raw x = v.2.1) :
    let f := v.1.1
    let R := v.1.2.1
    let w := v.1.2.2
    let s := setup f
    let z := withRing s R
    let a := branch f v.2 false i j
    let b := branch f v.2 true k l
    (¬ live z t (raw x) a b reuse w ∧
      (switchBad z t (raw x) a b reuse w ∨ issue (now s t (raw x) a b reuse R w) R)) ∨
      rowTail s t x a b reuse R w h.2.1 := by
  intro f R w s z a b
  let y := pair z t (raw x) a b reuse w
  have hm : missed s t x a b reuse (Gate.nand.truth i j) (bit reuse i j k l) R w := by
    unfold missed
    rw [hr]
    exact h.1
  have hp : ¬ covered s t (raw x) a b reuse R w := by
    rw [hr]
    exact fun hc => h.2.2 ⟨h.2.1,hc⟩
  have hf : (switchBad z t (raw x) a b reuse w ∨ issue (now s t (raw x) a b reuse R w) R) ∨
      rowTail s t x a b reuse R w h.2.1 :=
    reduction s t x (.leaf y.1) (.leaf y.2) (Gate.nand.truth i j) (bit reuse i j k l)
      R w.2.2 h.2.1 hx hm
  exact hf.imp_left fun he => ⟨fun hl => hp ⟨hl,he⟩,he⟩

variable (rows : RowLaws stock)
instance lawProb : IsProbabilityMeasure (law rows) := by
  change IsProbabilityMeasure ((uniform Random).prod (noises rows))
  infer_instance
def balance := (law rows).real (Set.ofPred (unaccounted t reuse i j k l))

theorem parent_bound :
    (law rows).real (Set.ofPred (parentFail t reuse i j k l)) ≤
      5633/2^53 + balance t reuse i j k l rows := by
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    (add_le_add ((measureReal_union_le _ _).trans ((add_le_add (weight_bound rows)
      (paid_bound t reuse i j k l rows)).trans (by norm_num))) (le_refl _)))
  intro u hu
  by_cases hk : FitsKey joint (setup u.1.1)
  · by_cases hp : paid t reuse i j k l u
    · exact Or.inl (Or.inr hp)
    · exact Or.inr ⟨hu,hk,hp⟩
  exact Or.inl (Or.inl hk)

def anyFail :=
  childFail t false i j v ∨ (reuse = false ∧ childFail t true k l v) ∨
    ¬ inside (setup v.1.1) (result3 t reuse i j k l v) (target reuse i j k l)

theorem circuit_bound :
    (law rows).real (Set.ofPred (anyFail t reuse i j k l)) ≤
      13825/2^53 + balance t reuse i j k l rows := by
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add (children40 rows t i j k l) (parent_bound t reuse i j k l rows)).trans
    (by rw [← add_assoc]; exact add_le_add_left (by norm_num) _)))
  intro u hu
  apply or_iff_not_imp_left.mpr
  intro h
  have hl : ¬ childFail t false i j u := fun he => h (Or.inl he)
  have hr : ¬ childFail t true k l u := fun he => h (Or.inr he)
  have hy := child_good t i j u false hl
  have hz := child_good t k l u true hr
  have ho := (hu.resolve_left hl).resolve_left (fun he => hr he.2)
  change parentFail t reuse i j k l u
  unfold parentFail
  rw [wires_eq]
  cases reuse
  · exact ⟨hy,hz,ho⟩
  · exact ⟨hy,hy,ho⟩
end Triple
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct
