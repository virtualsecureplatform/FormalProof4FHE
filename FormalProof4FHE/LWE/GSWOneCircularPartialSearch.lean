import FormalProof4FHE.LWE.GSWOneCircularSearchTail
import FormalProof4FHE.LWE.GSWOneCircularFiber

/-! # Bounding full recovery with known complementary coordinates -/

open Matrix OracleComp
open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.PartialSearch
open Prediction Restriction GSWSelfKey BoundedMoment

variable {q h l d r : ℕ} [NeZero q] (e : Fin h ⊕ Fin l ≃ Fin d)
  (χ : ProbComp (ZMod q))
local notation "Raw" => BatchTranscript (ZMod q) d r
local notation "Small" => BatchTranscript (ZMod q) h r

def extend (X : Small) (b : Bits l) (B : Masks q l r) : Raw :=
  (masks e (X.1,B), X.2 + vecMul (binaryEmbed b) B)

theorem full_law (K : Bits d → BatchTranscript (ZMod q) d r → ProbComp Bool) :
    evalDist (Pair.instanceDraw h r χ >>= fun x ↦ do
      let b ← $ᵗ Bits l
      let B ← $ᵗ Masks q l r
      K (join e Bool (x.1,b)) (extend e x.2 b B)) =
    evalDist (Pair.instanceDraw d r χ >>= fun x ↦ K x.1 x.2) := by
  simp only [Pair.instanceDraw, bind_assoc, pure_bind]
  conv_rhs => rw [← split_draw (join e Bool)]
  refine evalDist_bind_congr' _ fun a ↦ ?_
  rw [rotate]
  refine evalDist_bind_congr' _ fun b ↦ ?_
  conv_rhs => rw [← split_draw (masks e)]
  refine evalDist_bind_congr' _ fun A ↦ ?_
  rw [evalDist_bind_bind_swap]
  refine evalDist_bind_congr' _ fun B ↦ ?_
  refine evalDist_bind_congr' _ fun f ↦ ?_
  rw [joined, add_right_comm]
  rfl

theorem event {A : Type} [Fintype A] (P : ProbComp A) (K : A → ProbComp Bool) :
    (Pr[= true | P >>= K]).toReal =
      expectation P (fun x ↦ (Pr[= true | K x]).toReal) := by
  rw [← RandomCheck.indicator, Span.bind_E]
  simp only [RandomCheck.indicator]

variable (F : Bits l → BatchTranscript (ZMod q) d r → ProbComp (Bits d))

def project (X : Small) : ProbComp (Bits h) := do
  let b ← $ᵗ Bits l
  let B ← $ᵗ Masks q l r
  let t ← F b (extend e X b B)
  return ((join e Bool).symm t).1

def known (s : Bits d) := ((join e Bool).symm s).2

noncomputable def success :=
  expectation (Pair.instanceDraw d r χ) (fun x ↦ (Pr[= x.1 | F (known e x.1) x.2]).toReal)

theorem project_le :
    success e χ F ≤ RandomCheck.score (project e F) χ := by
  let K := fun (s : Bits d) (X : Raw) ↦ (fun t ↦ decide (t = s)) <$> F (known e s) X
  have he (s : Bits d) (X : Raw) :
      (Pr[= true | K s X]).toReal = (Pr[= s | F (known e s) X]).toReal := by
    rw [← RandomCheck.indicator, ← RandomCheck.indicator]
    simp [K, expectation_map]
  unfold success
  simp_rw [← he]
  rw [← event, ← probOutput_congr rfl (full_law e χ K), event]
  apply Span.mono_E
  intro x
  rw [← RandomCheck.indicator, ← RandomCheck.indicator]
  simp only [project, Span.bind_E, expectation_pure, K, known, Equiv.symm_apply_apply,
    expectation_map]
  refine Span.mono_E _ fun b ↦ Span.mono_E _ fun B ↦ Span.mono_E _ fun t ↦ ?_
  by_cases ht : t = join e Bool (x.1,b)
  · simp [ht]
  · simp only [decide_eq_true_eq, ite_eq_right ht]
    split <;> norm_num

end FormalProof4FHE.LWE.GSWOneCircular.PartialSearch
