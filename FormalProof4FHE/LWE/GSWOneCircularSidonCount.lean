import FormalProof4FHE.LWE.GSWOneCircularSidon

/-! # Counting the secrets covered by a finite menu of affine tables -/

open scoped FormalProof4FHE
namespace FormalProof4FHE.LWE.GSWOneCircular.Sidon

variable {n q W T : ℕ} {F : Table q n}

theorem unique {x y z w : Bits n} (hq : 2*W ≤ q) (ht : 4*T < W)
    (hx : Good W T F x) (hy : Good W T F y) (hz : Good W T F z) (hw : Good W T F w)
    (hne : x ≠ y) (h : code x y = code z w) : x = z ∧ y = w := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  have hall (j : Fin n) : x j = z j ∧ y j = w j := by
    by_cases hij : i = j
    · subst j
      have ha : ∀ a b c d : Bool, a ≠ b → digit a b = digit c d → a = c ∧ b = d := by decide
      exact ha _ _ _ _ hi (congrFun h i)
    exact pair_diff hq ht hx hy hz hw h i j hij hi
  exact ⟨funext fun j ↦ (hall j).1, funext fun j ↦ (hall j).2⟩

theorem count (hq : 2*W ≤ q) (ht : 4*T < W) (S : Finset (Bits n))
    (hs : ∀ x ∈ S, Good W T F x) :
    S.card * S.card ≤ 3^n + S.card := by
  classical
  let f : ↥S.offDiag → (Fin n → Fin 3) := fun p ↦ code p.val.1 p.val.2
  have hf : Function.Injective f := by
    intro p r he
    obtain ⟨hx,hy,hn⟩ := Finset.mem_offDiag.mp p.property
    obtain ⟨hz,hw,_⟩ := Finset.mem_offDiag.mp r.property
    obtain ⟨a,b⟩ := unique hq ht (hs _ hx) (hs _ hy) (hs _ hz) (hs _ hw) hn he
    exact Subtype.ext (Prod.ext a b)
  have h := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_coe, Finset.offDiag_card, Fintype.card_fun, Fintype.card_fin] at h
  omega

theorem menu {ι : Type} [Fintype ι] (hq : 2*W ≤ q) (ht : 4*T < W)
    (A : ι → Table q n) (S : Finset (Bits n)) (hs : ∀ x ∈ S, ∃ i, Good W T (A i) x) :
    S.card ≤ Fintype.card ι * (Nat.sqrt (3^n) + 1) := by
  classical
  let U := fun i ↦ S.filter (Good W T (A i))
  have hsub : S ⊆ Finset.univ.biUnion U := by
    intro x hx
    obtain ⟨i,hi⟩ := hs x hx
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hx,hi⟩⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  refine le_trans (b := ∑ _i : ι, (Nat.sqrt (3^n) + 1))
    (Finset.sum_le_sum fun i _ ↦ ?_) (by simp)
  have hc := count (F := A i) hq ht (U i) (fun _ h ↦ (Finset.mem_filter.mp h).2)
  by_cases h : (U i).card = 0
  · omega
  have hsq : ((U i).card - 1)^2 ≤ 3^n := by
    have h1 : 1 ≤ (U i).card := by omega
    have h2 := Nat.sub_add_cancel h1
    nlinarith
  rw [sq] at hsq
  have := Nat.le_sqrt.mpr hsq
  omega

end FormalProof4FHE.LWE.GSWOneCircular.Sidon
