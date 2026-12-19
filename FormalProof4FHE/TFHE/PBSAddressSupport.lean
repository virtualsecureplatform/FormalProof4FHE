module
public import FormalProof4FHE.TFHE.PBSAddressCompare
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Address
open Triple.Dormant
variable {Ω T Y : Type} [MeasurableSpace Ω] [Countable Ω]
    [MeasurableSpace T]
    (μ : Measure Ω) (ν : Measure T) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (P : Ω → Prop) (v : Ω → T) (f : Ω → T → Y)

theorem supported (hp : ∀ x, μ {x} ≠ 0 → ν {v x} ≠ 0)
    (y : Y) (h : (μ.prod ν).real {z | f z.1 z.2 = y} = 0) :
    Transport.mass μ P (fun x => f x (v x)) y = 0 := by
  let I := {x | P x ∧ f x (v x) = y}
  have he : I = ⋃ x ∈ I, ({x} : Set Ω) := by ext; simp
  rw [Transport.mass,measureReal_eq_zero_iff]
  change μ I = 0
  rw [he,measure_biUnion_null_iff (Set.to_countable I)]
  intro x hx
  rw [measureReal_eq_zero_iff] at h
  have hz := measure_mono_null (show ({x} : Set Ω) ×ˢ ({v x} : Set T) ⊆
    {z | f z.1 z.2 = y} by rw [Set.singleton_prod_singleton];exact Set.singleton_subset_iff.mpr hx.2)
      h
  rw [Measure.prod_prod] at hz
  by_contra hn
  exact mul_ne_zero hn (hp x hn) hz

theorem right_atom {A B : Type} [MeasurableSpace A] [MeasurableSpace B] (ρ : Measure A)
    (σ : Measure B) [SFinite σ] (u : A × B) (h : (ρ.prod σ) {u} ≠ 0) : σ {u.2} ≠ 0 := by
  intro he
  apply h
  obtain ⟨a,b⟩ := u
  rw [← Set.singleton_prod_singleton,Measure.prod_prod,show σ {b} = 0 from he,mul_zero]

variable {n : ℕ} (bits : Fin (n+1) → Bool) (t : Twiddles) (os : List Op) (o : Op)
    (rows : RowLaws stock)

theorem sample_atom (w : Batch (n+1)) (h : stockLaw rows (n+1) {w} ≠ 0) :
    testLaw rows {sample bits t os o w} ≠ 0 := by
  have hr : rowDist rows {w.2.2.2.2} ≠ 0 :=
    right_atom _ _ _ (right_atom _ _ _ (right_atom _ _ _ (right_atom _ _ _ h)))
  rw [testLaw,sample,← Set.singleton_prod_singleton,Measure.prod_prod,uniform_singleton]
  have hu (m : ℕ) : ((m:ENNReal)⁻¹) ≠ 0 := by simp
  exact mul_ne_zero (hu _) hr
end Circuit.Address
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
