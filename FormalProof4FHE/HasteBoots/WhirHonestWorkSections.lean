module
public import FormalProof4FHE.HasteBoots.WhirEtaTransfer

@[expose] public section
/-! Use the section budget itself for small exceptional sets. A product of
one free coordinate difference per point vanishes on the set while staying
outside the component prime. This avoids a factor proportional to the
number of rows in the mixed interpolation bound. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestWorkSections
open WhirEtaAgreement WhirEtaGeometry WhirIncidence WhirLine
open WhirSpace MvPolynomial Finset
open scoped Classical
noncomputable section

variable {F K V : Type} [Field F] [Field K] {n D A : ℕ}
    {xs : Fin n → K} {y : Rows K n} {extra : Witness K → Finset K}
    {x : Point K → Fin 3 → F} {s : Finset (Point K)} {c : Box} {p q : Poly F}

theorem smallSlice (a : V → Fin 3 → F) {P : Ideal (Poly F)}
    (h : P ∈ (locus p q).minimalPrimes) (u : Finset V) (size : ∀ k, u.card ≤ c k) :
    Slice a c P u := by
  have build (v : Finset V) : ∃ r : Poly F, r.totalDegree ≤ v.card ∧ r ∉ P ∧
      ∀ i ∈ v, eval (a i) r = 0 := by
    induction v using Finset.induction_on with
    | empty => exact ⟨1,by simp,h.1.1.one_notMem,by simp⟩
    | @insert i v hi ih =>
      obtain ⟨r,dr,out,van⟩ := ih
      obtain ⟨k,hk⟩ := free_coordinate h (a i)
      refine ⟨r * (X k - C (a i k)),?_,fun e => (h.1.1.mem_or_mem e).elim out hk,?_⟩
      · rw [card_insert_of_notMem hi]
        exact (totalDegree_mul _ _).trans (Nat.add_le_add dr
          ((totalDegree_sub _ _).trans (by simp)))
      intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · simp
      · simp [van j hj]
  obtain ⟨r,dr,out,van⟩ := build u
  exact ⟨r,fun k => (degreeOf_le_totalDegree _ k).trans (dr.trans (size k)),out,van⟩

theorem sparse {w : ℕ} (lo : D < A) (hi : A ≤ n) (ratio : n-D ≤ 4*(A-D))
    (bad : ∀ i ∈ s, Bad xs y extra D A i)
    (few : (fixed s (hit xs y)).card ≤ D) (cuts : cut (hit xs y) s w) :
    s.card ≤ 4*w := by
  have b := incidence (D := D) (B := 1) (w := w) s (hit xs y)
    (fun p h => (bad p h).2.1) hi (Or.inl few) (fun i h => by simpa using cuts i h)
  rw [mul_one] at b
  apply Nat.le_of_mul_le_mul_right _ (Nat.sub_pos_of_lt lo)
  rw [mul_right_comm 4]
  exact b.trans (Nat.mul_le_mul_right w ratio)

variable [Fintype K] (distinct : Function.Injective xs) (four : ∀ r, (extra r).card ≤ 4)
    (lo : D < A) (hi : A ≤ n) (ratio : n-D ≤ 4*(A-D))
    (wide : ∀ j, loss n ≤ c j)

include distinct four lo hi ratio wide

theorem sections (test : Tests xs y x s c) (bad : ∀ i ∈ s, Bad xs y extra D A i)
    {w : ℕ} (sects : Sections x p q c s w) : s.card ≤ 4*w := by
  by_cases many : D < (fixed s (hit xs y)).card
  · have size := common_bound xs y extra distinct four s (fun i h => (bad i h).1)
      (fun i h => (bad i h).2.2) many
    obtain ⟨P,h,_,top⟩ := sects
    exact (top _ (Finset.Subset.refl _) (smallSlice x h s fun k => size.trans (wide k))).trans
      (Nat.le_mul_of_pos_left _ (by decide))
  exact sparse lo hi ratio bad (le_of_not_gt many) (is_curve test (Finset.Subset.refl _) sects)

theorem prime (inj : Set.InjOn x s) (hp : Prime p)
    (zero : ∀ i ∈ s, eval (x i) p = 0) (test : Tests xs y x s c)
    (bad : ∀ i ∈ s, Bad xs y extra D A i) :
    s.card ≤ 16 * mix (deg p) c c := by
  have pos (k) : 0 < c k := lt_of_lt_of_le (by unfold loss; omega) (wide k)
  by_cases many : D < (fixed s (hit xs y)).card
  · have sz := common_bound xs y extra distinct four s (fun i h => (bad i h).1)
      (fun i h => (bad i h).2.2) many
    have ht := mix_pos hp (c := fun _ => 1) (fun _ => by decide)
    have mul := Nat.mul_le_mul_right (loss n) ht
    have ub := mix_mono (a := deg p) le_rfl (b := fun _ => 1) pos (c := fun _ => loss n) wide
    unfold mix at mul ub ⊢
    simp only [mul_one,one_mul] at mul ub
    linarith only [mul,ub,sz]
  rw [show 16 * mix (deg p) c c = 4 * (4 * mix (deg p) c c) by ring]
  apply sparse lo hi ratio bad (le_of_not_gt many)
  intro j hj
  obtain ⟨r,dr,eq⟩ := test j
  have proper : ¬ p ∣ r := by
    rintro ⟨u,rfl⟩
    apply hj
    exact mem_filter.mpr ⟨mem_univ _,fun i hi => (eq i hi).mpr (by simp [zero i hi])⟩
  let t := slice s (hit xs y) j
  have sub : t ⊆ s := filter_subset _ _
  have parts := components x t (inj.mono sub) hp proper
    (fun i hi => ⟨zero i (sub hi),(eq i (sub hi)).mp (mem_filter.mp hi).2⟩) pos
  refine le_trans ?_ (Nat.mul_le_mul_left 4 (mix_mono le_rfl dr le_rfl))
  rw [← mul_one t.card]
  apply aggregate parts
  intro u hu v _ sec
  have inc := hu.trans sub
  have tests : Tests xs y x u c := by
    intro i
    obtain ⟨f,hf,he⟩ := test i
    exact ⟨f,hf,fun a h => he a (inc h)⟩
  rw [mul_one]
  exact sections distinct four lo hi ratio wide tests (fun i h => bad i (inc h)) sec

theorem surface (inj : Set.InjOn x s) (nz : p ≠ 0)
    (zero : ∀ i ∈ s, eval (x i) p = 0) (test : Tests xs y x s c)
    (bad : ∀ i ∈ s, Bad xs y extra D A i) :
    s.card ≤ 16 * mix (deg p) c c := by
  induction p using UniqueFactorizationMonoid.induction_on_prime generalizing s with
  | h₁ => exact (nz rfl).elim
  | h₂ p unit =>
    have e : s = ∅ := Finset.eq_empty_of_forall_notMem fun i hi =>
      (unit.map (eval (x i))).ne_zero (zero i hi)
    simp [e]
  | h₃ a p na hp ih =>
    let t := s.filter fun i => eval (x i) p = 0
    let u := s.filter fun i => eval (x i) a = 0
    have parts : s = t ∪ u := by
      ext i
      simp only [t,u,mem_filter,mem_union]
      have z := zero i
      rw [map_mul,mul_eq_zero] at z
      tauto
    have tests (v : Finset (Point K)) (h : v ⊆ s) : Tests xs y x v c := by
      intro j
      obtain ⟨r,dr,eq⟩ := test j
      exact ⟨r,dr,fun i hi => eq i (h hi)⟩
    have st : t ⊆ s := filter_subset _ _
    have su : u ⊆ s := filter_subset _ _
    have fst := prime distinct four lo hi ratio wide (inj.mono st) hp
      (fun _ h => (mem_filter.mp h).2) (tests _ st) (fun i h => bad i (st h))
    have snd := ih (inj.mono su) na (fun _ h => (mem_filter.mp h).2)
      (tests _ su) (fun i h => bad i (su h))
    rw [parts,deg_mul hp.ne_zero na,mix_add,Nat.mul_add]
    exact (card_union_le _ _).trans (Nat.add_le_add fst snd)

end
end FormalProof4FHE.HasteBoots.WhirHonestWorkSections
