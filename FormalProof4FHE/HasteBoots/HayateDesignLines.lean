module
public import FormalProof4FHE.HasteBoots.HayateDesignMoment

@[expose] public section
/-! The rank-one incidence estimate follows from injectivity on any k coordinates. -/
namespace FormalProof4FHE.HasteBoots.HayateDesign
open Finset Module
open scoped Classical
noncomputable section

variable {F V J I : Type} [Field F] [Fintype F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] [Fintype V] [Fintype I]


theorem lines (p : I → V →ₗ[F] F) (L : I → V →ₗ[F] (J → F))
    {k : ℕ} (hk : 0 < k) (kn : k ≤ Fintype.card I)
    (mds : ∀ T : Finset I, T.card = k → ∀ v : V, (∀ i ∈ T, p i v = 0) → v = 0) :
    incidence p L 1 (2 * Fintype.card F ^ (k-1)) := by
  intro s
  let B := (spaces F V 1).filter fun U => profile p L U = s
  by_cases empty : B = ∅
  · change B.card * _ ≤ _
    simp [empty]
  obtain ⟨a,ha⟩ := nonempty_iff_ne_empty.mpr empty
  have rank (U : ↥B) : finrank F U.val = 1 :=
    (mem_filter.mp (mem_filter.mp U.property).1).2
  have pick (U : ↥B) : ∃ x ∈ U.val, x ≠ (0 : V) := by
    apply Submodule.exists_mem_ne_zero_of_ne_bot (p := U.val)
    intro e
    have h := rank U
    rw [e,finrank_bot] at h
    contradiction
  choose x mem nz using pick
  let S := univ.filter fun i => 0 < s i
  have vanish (U : ↥B) (i : I) (hi : i ∈ S) : p i (x U) = 0 := by
    have pos := (mem_filter.mp hi).2
    rw [← (mem_filter.mp U.property).2] at pos
    have eq : U.val ⊓ (LinearMap.ker (p i) ⊓ LinearMap.ker (L i)) = U.val :=
      Submodule.eq_of_le_of_finrank_le inf_le_left ((rank U).le.trans pos)
    exact ((show x U ∈ U.val ⊓ (LinearMap.ker (p i) ⊓ LinearMap.ker (L i)) by
      rw [eq]; exact mem U).2.1)
  let A : ↥B := ⟨a,ha⟩
  have size : S.card < k := by
    by_contra! big
    obtain ⟨T,sub,hT⟩ := exists_subset_card_eq big
    exact nz A (mds T hT _ fun i hi => vanish A i (sub hi))
  have total : ∑ i, s i = S.card := by
    unfold S
    rw [← Nat.cast_id (card _),← sum_boole]
    refine sum_congr rfl fun i _ => ?_
    have h : s i ≤ 1 := by
      rw [← (mem_filter.mp ha).2]
      exact (Submodule.finrank_mono inf_le_left).trans (rank A).le
    split <;> omega
  obtain ⟨T,sub,_,hT⟩ := exists_subsuperset_card_eq (subset_univ S) size.le
    (by simpa using kn)
  let D := (univ : Finset F).erase 0
  let f : ↥B × ↥D → V := fun z => z.2.val • x z.1
  have nonzero (z : ↥B × ↥D) : f z ≠ 0 :=
    smul_ne_zero (mem_erase.mp z.2.property).1 (nz z.1)
  have span (z : ↥B × ↥D) : Submodule.span F {f z} = z.1.val := by
    apply Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem ..).mpr
      (z.1.val.smul_mem _ (mem z.1)))
    rw [rank,finrank_span_singleton (nonzero z)]
  let g : ↥B × ↥D → (↥(T \ S) → F) := fun z i => p i.val (f z)
  have inj : Function.Injective g := by
    rintro ⟨U,c⟩ ⟨W,d⟩ same
    have eq : f (U,c) = f (W,d) := by
      apply sub_eq_zero.mp
      apply mds T hT
      intro i hi
      rw [map_sub,sub_eq_zero]
      by_cases h : i ∈ S
      · simp [f,vanish U i h,vanish W i h]
      exact congrFun same ⟨i,mem_sdiff.mpr ⟨hi,h⟩⟩
    have uw : U = W := Subtype.ext (by
      change (U,c).1.val = (W,d).1.val
      rw [← span,← span,eq])
    subst W
    exact Prod.ext rfl (Subtype.ext (smul_left_injective F (nz U) eq))
  have bound := Fintype.card_le_of_injective g inj
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_coe,Fintype.card_coe,Fintype.card_coe,card_sdiff_of_subset sub,
    hT,show D.card = Fintype.card F - 1 by simp [D]] at bound
  rw [total]
  let q := Fintype.card F
  have q2 : 2 ≤ q := Fintype.one_lt_card
  apply Nat.le_of_mul_le_mul_right _ (show 0 < q by omega)
  change B.card * q^S.card * q ≤ 2*q^(k-1)*q
  calc
    _ ≤ B.card * q^S.card * (2*(q-1)) := Nat.mul_le_mul_left _ (by omega)
    _ = 2*(B.card*(q-1)*q^S.card) := by ac_rfl
    _ ≤ 2*(q^(k-S.card)*q^S.card) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ bound)
    _ = _ := by rw [← pow_add,Nat.sub_add_cancel size.le,mul_assoc,← pow_succ,
      Nat.sub_add_cancel hk]

end
end FormalProof4FHE.HasteBoots.HayateDesign
