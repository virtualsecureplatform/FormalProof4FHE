module
public import FormalProof4FHE.HasteBoots.WhirEtaGeometry

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirEtaCounting
open WhirEtaAgreement WhirEtaGeometry WhirIncidence WhirLine WhirInterpolation
open WhirAgreement (matchesAt)
open WhirCounting (jet Regular)
open WhirClassicalRounds
open WhirGoldFour (K)
open NativeFields (goldilocksModulus)
open Polynomial Finset
open scoped Classical

noncomputable section
variable {F : Type} [Field F] [Fintype F] {n D A m J Z B k : ℕ} {agr : ℚ}

def project (P : Point F → Prop) := univ.filter fun z => ∃ p, P (z,p)

theorem project_bound {P : Point F → Prop} {b : ℕ}
    (h : ∀ s : Finset (Point F), (∀ p ∈ s, P p) → s.card ≤ b) : (project P).card ≤ b := by
  have existsP (z : F) (hz : z ∈ project P) : ∃ p, P (z,p) := (mem_filter.mp hz).2
  choose! f hf using existsP
  let g (z : F) := (z,f z)
  have inj : Function.Injective g := fun _ _ e => congrArg Prod.fst e
  rw [← card_image_of_injective (project P) inj]
  apply h
  intro p hp
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hp
  exact hf z hz

theorem cost_le (δ D J B Z i : ℕ) : cost δ D J B Z i ≤ cost δ D J B Z 0 := by
  simp only [cost,Nat.sub_zero]
  gcongr <;> omega

def budget (n D J B Z : ℕ) (δ : ℕ := 4) (R : ℕ := 4) :=
  Z + J * (loss n δ * ordinaryCost δ D (Z+J)) + B * (R * loss n δ * cost δ D J B Z 0)

/-- Power batching of δ+1 tables. The geometry ratio R is chosen
    independently of the degree of the challenge path. -/
theorem power {δ R : ℕ} (pos : 0 < δ) (positive : 0 < R) (large : R ≤ loss n δ)
    (c : Certificate n k agr) (xs : Fin n → F) (y : Rows F n δ)
    (extra : Witness F δ → Finset F) (extraBound : ∀ r, (extra r).card ≤ δ)
    (distinct : Function.Injective xs) (ratio : n-(k-1) ≤ R*(c.A-(k-1)))
    (fact : ∀ l ≤ k-1, (l.factorial : F) ≠ 0)
    (char : ∀ i : ℕ, 0 < i → i ≤ c.J → (i : F) ≠ 0) :
    ∃ exc : Finset F, exc.card ≤ budget n (k-1) c.J c.B (δ*c.Z+(δ-1)) δ R ∧
      ∀ z ∉ exc, ∀ p : F[X], p.natDegree ≤ k-1 → c.A ≤ (matchesAt xs (batch y z) p).card →
        Certified xs y (k-1) extra (z,p) := by
  let v := fun i => WhirAuxLinear.poly (fun j => y j i)
  obtain ⟨q,hq,vanish⟩ := WhirEtaInterpolation.interpolant pos c.valid c.degree
    c.positive xs v distinct (fun _ => WhirAuxLinear.degree _)
  have nz (z) : Coeff q z ≠ 0 := (vanish z).1
  obtain ⟨d,hd,pre,sz,top,nzHead⟩ := peak q hq nz
  have h := (numeric c).1
  have hk := c.degree
  have hj := h.2.2.1
  have ha : k-1 < c.A := by omega
  let fail := Bad xs y extra (k-1) c.A
  let ordinary (i : ℕ) := project fun p => fail p ∧ WhirOrdinary.regular (headEq q d p.1) i p.2
  let joint (i : ℕ) := project fun p => fail p ∧ Regular (jet (Coeff q p.1)) i p.2
  let Z := δ*c.Z+(δ-1)
  have ord (i : ℕ) : (ordinary i).card ≤ loss n δ * ordinaryCost δ (k-1) (Z+c.J) := by
    apply project_bound
    intro s hs
    obtain ⟨r,hr,er⟩ := WhirOrdinary.stage q hq d i
    apply curves xs y extra distinct extraBound ha h.2.1 ratio large (fun p hp => (hs p hp).1)
    apply ordinary_cover pos xs y s (by omega) hj fact hr
    intro p hp
    refine ⟨(hs p hp).1.1,?_⟩
    simp only [WhirOrdinary.val,WhirTaylor.sep,er]
    exact (hs p hp).2
  have reg (i : ℕ) (hi : i < c.B) :
      (joint i).card ≤ R * loss n δ * cost δ (k-1) c.J c.B Z 0 := by
    apply project_bound
    intro s hs
    have cov := stage_cover pos xs y q hq h.2.2.2.1 (by omega) fact i hi s
      (fun p hp => ⟨(hs p hp).1.1,(hs p hp).2⟩)
    exact (sheets xs y extra distinct extraBound ha h.2.1 ratio large positive (fun p hp => (hs p hp).1) cov).trans
      (Nat.mul_le_mul_left _ (cost_le _ _ _ _ _ _))
  refine ⟨pre ∪ (range c.J).biUnion ordinary ∪ (range c.B).biUnion joint,?_,?_⟩
  · unfold budget
    refine (card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans
      (Nat.add_le_add sz (card_biUnion_le.trans ?_))) (card_biUnion_le.trans ?_))
    · simpa only [sum_const,card_range,smul_eq_mul] using
        sum_le_sum (s := range c.J) (fun i _ => ord i)
    · simpa only [sum_const,card_range,smul_eq_mul] using
        sum_le_sum (s := range c.B) (fun i hi => reg i (mem_range.mp hi))
  intro z out p dp many
  by_contra no
  have bad : fail (z,p) := ⟨dp,many,no⟩
  have sol := (vanish z).2 p (by omega) (matchesAt xs (batch y z) p) many (by
    intro i hi
    simpa only [v,WhirAuxLinear.evaluate,batch] using (mem_filter.mp hi).2)
  simp only [mem_union,not_or] at out
  rcases WhirIncidence.split q z p (top z)
      (fun i hi le => char i hi (le.trans (hd.trans h.2.2.2.1))) sol with tail|regular
  · have dg : (headEq q d z).natDegree ≤ c.J :=
      ((WhirCounting.bounds (Coeff q z) (nz z)).2.2 d).trans (Nat.sub_le _ _)
    obtain ⟨i,hi,hr⟩ := WhirOrdinary.split _ (nzHead z out.1.1) _ tail
      (fun j hj le => char _ hj (le.trans dg))
    exact out.1.2 (mem_biUnion.mpr ⟨i,mem_range.mpr (hi.trans_le dg),
      mem_filter.mpr ⟨mem_univ _,p,bad,hr⟩⟩)
  · obtain ⟨i,hi,hr⟩ := regular
    exact out.2 (mem_biUnion.mpr ⟨i,mem_range.mpr (hi.trans_le hd),
      mem_filter.mpr ⟨mem_univ _,p,bad,hr⟩⟩)

theorem quartic (c : Certificate n k agr) (xs : Fin n → F) (y : Rows F n)
    (extra : Witness F → Finset F) (four : ∀ r, (extra r).card ≤ 4)
    (distinct : Function.Injective xs) (ratio : n-(k-1) ≤ 4*(c.A-(k-1)))
    (fact : ∀ l ≤ k-1, (l.factorial : F) ≠ 0)
    (char : ∀ i : ℕ, 0 < i → i ≤ c.J → (i : F) ≠ 0) :
    ∃ exc : Finset F, exc.card ≤ budget n (k-1) c.J c.B (4*c.Z+3) ∧
      ∀ z ∉ exc, ∀ p : F[X], p.natDegree ≤ k-1 → c.A ≤ (matchesAt xs (batch y z) p).card →
        Certified xs y (k-1) extra (z,p) := by
  exact power (by decide : 0 < 4) (by decide : 0 < 4) (by unfold loss; omega)
    c xs y extra four distinct ratio fact char

abbrev initial := aux14 ⟨0,by decide +kernel⟩

theorem checked : budget (2^17) (2^15-1) initial.J initial.B (4*initial.Z+3) < 2^85 := by
  decide +kernel

theorem auxiliary (xs : Fin (2^17) → K) (y : Rows K (2^17)) (distinct : Function.Injective xs)
    (extra : Witness K → Finset K) (four : ∀ r, (extra r).card ≤ 4) :
    ∃ exc : Finset K, exc.card < 2^85 ∧ ∀ z ∉ exc, ∀ p : K[X], p.natDegree ≤ 2^15-1 →
      initial.A ≤ (matchesAt xs (batch y z) p).card → Certified xs y (2^15-1) extra (z,p) := by
  have char (i : ℕ) (hi : 0 < i) (le : i ≤ initial.J) : (i : K) ≠ 0 := by
    intro zero
    exact Nat.not_dvd_of_pos_of_lt hi (le.trans_lt (show initial.J < goldilocksModulus by decide +kernel))
      ((CharP.cast_eq_zero_iff K goldilocksModulus i).mp zero)
  obtain ⟨s,b,h⟩ := quartic (n := 2^17) (k := 2^15) initial xs y extra four distinct
    (by decide +kernel) (fun i hi => WhirTaylor.factorial _ (hi.trans_lt
      (show 2^15-1 < goldilocksModulus by decide +kernel))) char
  exact ⟨s,b.trans_lt checked,h⟩

end
end FormalProof4FHE.HasteBoots.WhirEtaCounting
