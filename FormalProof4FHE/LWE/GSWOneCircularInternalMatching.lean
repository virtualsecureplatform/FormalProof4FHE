import FormalProof4FHE.LWE.GSWOneCircularInternalCover

/-! # Cancellation outside matchings of size twice the scale -/

open OracleComp
open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.Internal
open Interaction

variable {d b m : ℕ} (e : (Fin 2 × Fin b) × Fin m ≃ Fin d)

local notation "Rows" => Groups (d.choose 2)

def incident (c : Triangle.Index d) (x : Fin d) :=
  x = (Half.pair c).1 ∨ x = (Half.pair c).2

def hasMatching (r : ℕ) (A : Rows) :=
  ∃ f : Fin 2 × Fin r → Triangle.Index d, (∀ i, f i ∈ A) ∧
    ∀ i j x, incident (f i) x → incident (f j) x → i = j

theorem forces_internal (r : ℕ) (A : Rows)
    (h : r ≤ (touches (side e 0) A).card ∧ r ≤ (touches (side e 1) A).card) :
    hasMatching r (A.filter fun c ↦ label e (Half.pair c).1 = label e (Half.pair c).2) := by
  have hs (u : Fin 2) : r ≤ (touches (side e u) A).card := by
    fin_cases u
    · exact h.1
    · exact h.2
  let pick (u : Fin 2) : Fin r ↪ Fin b :=
    (Fin.castLEEmb (hs u)).trans ((touches (side e u) A).orderEmbOfFin rfl).toEmbedding
  have hm (i : Fin 2 × Fin r) :
      ∃ c ∈ A, withinBlock ((side e i.1).part (pick i.1 i.2)) c := by
    have hi : pick i.1 i.2 ∈ touches (side e i.1) A :=
      ((touches (side e i.1) A).orderIsoOfFin rfl (Fin.castLE (hs i.1) i.2)).property
    exact (Finset.mem_filter.mp hi).2
  choose f hf hin using hm
  have hl (i : Fin 2 × Fin r) (x : Fin d) (hx : incident (f i) x) :
      label e x = (i.1, pick i.1 i.2) := by
    apply label_part
    rcases hx with rfl | rfl
    · exact (hin i).1
    · exact (hin i).2
  refine ⟨f, fun i ↦ Finset.mem_filter.mpr ⟨hf i,?_⟩, ?_⟩
  · exact (hl i _ (.inl rfl)).trans (hl i _ (.inr rfl)).symm
  rintro ⟨u,i⟩ ⟨v,j⟩ x hi hj
  have he := (hl _ x hi).symm.trans (hl _ x hj)
  change (u, pick u i) = (v, pick v j) at he
  have huv : u = v := congrArg Prod.fst he
  subst v
  exact Prod.ext rfl ((pick u).injective (congrArg Prod.snd he))

theorem forces_matching (r : ℕ) (A : Rows)
    (h : r ≤ (touches (side e 0) A).card ∧ r ≤ (touches (side e 1) A).card) :
    hasMatching r A := by
  obtain ⟨f,hf,hi⟩ := forces_internal e r A h
  exact ⟨f, fun i ↦ (Finset.mem_filter.mp (hf i)).1, hi⟩

theorem matching_congr (r : ℕ) (f g : Rows → ℝ)
    (hg : ∀ A, hasMatching r A → f A = g A) : project e r f = project e r g := by
  refine Finset.sum_congr rfl fun A ha ↦ ?_
  rw [hg A (forces_matching e r A (Finset.mem_filter.mp ha).2)]

end FormalProof4FHE.LWE.GSWOneCircular.Internal
