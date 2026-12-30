module
public import FormalProof4FHE.HasteBoots.HayateDesignIncidence

@[expose] public section
/-! Specialization of the proved incidence bound to every committed stage. -/
namespace FormalProof4FHE.HasteBoots.HayateDesign
open Finset Module Polynomial
open scoped Classical
noncomputable section

open HayateOrbit HayateOrbit.Profile WhirParameters

variable {F : Type} [Field F]
variable [Fintype F]

def countOrbit (g : F) (s : Stage) (r : ℕ) :=
  incidence (first (K := s.K) (N := s.N) g) (tailRows (W := s.w-1) g) r (cap s r)

theorem stage_incidence (j : Fin 6) (field : Fintype.card F = goldilocksPrime)
    {g : F} (root : IsPrimitiveRoot g (stage j).N)
    {r : ℕ} (hr : r ∈ Icc 1 (stage j).w) :
    countOrbit g (stage j) r := by
  obtain ⟨pos,hi⟩ := mem_Icc.mp hr
  have geometry : ∀ i : Fin 6, (stage i).w ≤ (stage i).K := by decide +kernel
  simpa only [countOrbit,cap,degree,field] using
    orbit_incidence root (params j).2.1 pos (hi.trans (geometry j))
      (W := (stage j).w - 1) (by omega)

/-- A single exceptional set covers all right-hand sides and received words. -/
theorem projected_design (j : Fin 6) (field : Fintype.card F = goldilocksPrime)
    {g : F} (root : IsPrimitiveRoot g (stage j).N) :
    let s := stage j
    ∃ bad : Finset (Fin s.N → Fin (s.w-1) → F),
      bad.card * 2^268 ≤ Fintype.card (Fin s.N → Fin (s.w-1) → F) ∧
      ∀ a ∉ bad,
        let C := fun i v => projected (k := s.K) g a i v
        (∀ y, design F (agreeing C y) s.t s.w) ∧
        lists univ C s.A s.w := by
  let s := stage j
  have count : ∀ r ∈ Icc 1 s.w, countOrbit g s r :=
    fun _ hr => stage_incidence j field root hr
  obtain ⟨bad,h,ok⟩ := gold_design j (first g) (tailRows (W := s.w-1) g)
    field (Fintype.card_fin _) count
  refine ⟨bad,h.trans (le_of_eq ?_),fun a ha => ?_⟩
  · exact congrArg (@Fintype.card _) (Subsingleton.elim _ _)
  have good := ok a ha
  rw [cyclic] at good
  exact good

end
end FormalProof4FHE.HasteBoots.HayateDesign
