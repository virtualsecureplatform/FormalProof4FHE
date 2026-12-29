module
public import FormalProof4FHE.HasteBoots.WhirHonestWorkSections

@[expose] public section
/-! Specialize the improved mixed incidence estimate to the first auxiliary round. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestWorkEta
open WhirEtaAgreement WhirEtaGeometry WhirIncidence WhirLine WhirInterpolation
open WhirEtaCounting (initial project project_bound)
open WhirCounting (jet Regular)
open WhirClassicalRounds
open WhirGoldFour (K)
open NativeFields (goldilocksModulus)
open Polynomial
open Finset hiding val
open WhirAgreement (matchesAt)
open scoped Classical
noncomputable section
variable {F : Type} [Field F] {n A D J B m Z : ℕ}
section
open WhirJointGeometry hiding bounds cost test
open WhirSpace
theorem sectionBound [Fintype F] (xs : Fin n → F) (y : Rows F n)
    (q : VectorP F D A m B J) (weight : ∀ j, Weight j.1.val Z (q j))
    (bj : B ≤ J) (fact : ∀ l ≤ D, (l.factorial : F) ≠ 0)
    (i : ℕ) (hi : i < B) (s : Finset (Point F))
    (info : ∀ p ∈ s, p.2.natDegree ≤ D ∧ Regular (jet (Coeff q p.1)) i p.2)
    (extra : Witness F → Finset F) (distinct : Function.Injective xs)
    (four : ∀ r, (extra r).card ≤ 4) (lo : D < A) (high : A ≤ n)
    (ratio : n-D ≤ 4*(A-D)) (wide : ∀ k, loss n ≤ bounds 4 D J B Z 0 k)
    (bad : ∀ p ∈ s, Bad xs y extra D A p) :
    s.card ≤ 16 * cost 4 D J B Z 0 := by
  by_cases ne : s.Nonempty
  case neg => simp [Finset.not_nonempty_iff_eq_empty.mp ne]
  let E := FractionRing F[X]
  let φ := algebraMap F[X] E
  have inj : Function.Injective φ := IsFractionRing.injective _ _
  have one : Set.InjOn (coords φ) s := by
    intro p _ r _ eq
    exact Prod.ext (C_injective (inj (congrFun eq 0))) (inj (congrFun eq 1))
  have h := stage_expr q i weight
  obtain ⟨Q,hQ,eq⟩ := h.coordinates φ
  have reg (p) (hp : p ∈ s) : val (stage q i) p.1 p.2 = 0 ∧ val (sep (stage q i)) p.1 p.2 ≠ 0 := by
    simp only [val,sep,stage,derivative_map]
    exact (info p hp).2
  have nz : Q ≠ 0 := by
    intro zero
    obtain ⟨p,hp⟩ := ne
    have flat : stage q i p.1 p.2 = 0 := by
      apply Polynomial.funext
      intro y
      apply inj
      rw [← eq,zero,map_zero,eval_zero,map_zero]
    apply (reg p hp).2
    simp [val,sep,flat]
  have vanish (p) (hp : p ∈ s) : MvPolynomial.eval (coords φ p) Q = 0 :=
    (eq _ _ _).trans ((congrArg φ (reg p hp).1).trans (map_zero φ))
  have tests : Tests xs y (coords φ) s (bounds 4 D J B Z i) := by
    intro j
    obtain ⟨r,hr,er⟩ := test h (by omega) (by omega) fact (xs j) (WhirAuxLinear.poly (fun l => y l j)) (WhirAuxLinear.degree _)
    obtain ⟨v,hv,ev⟩ := hr.coordinates φ
    refine ⟨v,hv,fun p hp => ?_⟩
    unfold WhirJointGeometry.coords
    rw [ev,← map_zero φ,inj.eq_iff]
    simpa only [hit,batch,WhirAuxLinear.evaluate,val] using er _ _ (info p hp).1 (reg p hp).1 (reg p hp).2
  have le : bounds 4 D J B Z i ≤ bounds 4 D J B Z 0 := by
    intro j
    fin_cases j <;> simp [bounds] <;> gcongr <;> omega
  have large : Tests xs y (coords φ) s (bounds 4 D J B Z 0) := by
    intro j
    obtain ⟨r,hr,eq⟩ := tests j
    exact ⟨r,hr.trans le,eq⟩
  refine (WhirHonestWorkSections.surface distinct four lo high ratio wide one nz vanish
    large bad).trans (Nat.mul_le_mul_left _ ?_)
  have h' := mix_mono hQ (le_refl (bounds 4 D J B Z 0)) (le_refl (bounds 4 D J B Z 0))
  exact h'.trans (mix_mono (a' := ![Z,J,B]) (by
    intro j
    fin_cases j <;> simp) le_rfl le_rfl)

end

variable [Fintype F] {k : ℕ} {agr : ℚ}
def budget (n D J B Z : ℕ) :=
  Z + J * (loss n * ordinaryCost 4 D (Z+J)) + B * (16 * cost 4 D J B Z 0)

theorem quartic (c : Certificate n k agr) (xs : Fin n → F) (y : Rows F n)
    (extra : Witness F → Finset F) (four : ∀ r, (extra r).card ≤ 4)
    (distinct : Function.Injective xs) (ratio : n-(k-1) ≤ 4*(c.A-(k-1)))
    (wide : ∀ j, loss n ≤ bounds 4 (k-1) c.J c.B (4*c.Z+3) 0 j) (fact : ∀ l ≤ k-1, (l.factorial : F) ≠ 0)
    (char : ∀ i : ℕ, 0 < i → i ≤ c.J → (i : F) ≠ 0) :
    ∃ exc : Finset F, exc.card ≤ budget n (k-1) c.J c.B (4*c.Z+3) ∧
      ∀ z ∉ exc, ∀ p : F[X], p.natDegree ≤ k-1 → c.A ≤ (matchesAt xs (batch y z) p).card →
        Certified xs y (k-1) extra (z,p) := by
  let v := fun i => WhirAuxLinear.poly (fun j => y j i)
  obtain ⟨q,hq,vanish⟩ := WhirEtaInterpolation.quartic_interpolant c.valid c.degree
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
  let Z := 4*c.Z+3
  have ord (i : ℕ) : (ordinary i).card ≤ loss n * ordinaryCost 4 (k-1) (Z+c.J) := by
    apply project_bound
    intro s hs
    obtain ⟨r,hr,er⟩ := WhirOrdinary.stage q hq d i
    apply curves xs y extra distinct four ha h.2.1 ratio (by unfold loss; omega) (fun p hp => (hs p hp).1)
    apply ordinary_cover (by decide) xs y s (by omega) hj fact hr
    intro p hp
    refine ⟨(hs p hp).1.1,?_⟩
    simp only [WhirOrdinary.val,WhirTaylor.sep,er]
    exact (hs p hp).2
  have reg (i : ℕ) (hi : i < c.B) :
      (joint i).card ≤ 16 * cost 4 (k-1) c.J c.B Z 0 := by
    apply project_bound
    intro s hs
    exact sectionBound xs y q hq h.2.2.2.1 fact i hi s
      (fun p hp => ⟨(hs p hp).1.1,(hs p hp).2⟩) extra distinct four ha h.2.1 ratio wide
      (fun p hp => (hs p hp).1)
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


theorem checked : budget (2^17) (2^15-1) initial.J initial.B (4*initial.Z+3) < 2^71 := by
  decide +kernel

theorem auxiliary (xs : Fin (2^17) → K) (y : Rows K (2^17)) (distinct : Function.Injective xs)
    (extra : Witness K → Finset K) (four : ∀ r, (extra r).card ≤ 4) :
    ∃ exc : Finset K, exc.card < 2^71 ∧ ∀ z ∉ exc, ∀ p : K[X], p.natDegree ≤ 2^15-1 →
      initial.A ≤ (matchesAt xs (batch y z) p).card → Certified xs y (2^15-1) extra (z,p) := by
  have char (i : ℕ) (hi : 0 < i) (le : i ≤ initial.J) : (i : K) ≠ 0 := by
    intro zero
    exact Nat.not_dvd_of_pos_of_lt hi (le.trans_lt (show initial.J < goldilocksModulus by decide +kernel))
      ((CharP.cast_eq_zero_iff K goldilocksModulus i).mp zero)
  obtain ⟨s,b,h⟩ := quartic (n := 2^17) (k := 2^15) initial xs y extra four distinct
    (by decide +kernel) (by intro j; fin_cases j <;> decide +kernel)
    (fun i hi => WhirTaylor.factorial _ (hi.trans_lt
      (show 2^15-1 < goldilocksModulus by decide +kernel))) char
  exact ⟨s,b.trans_lt checked,h⟩

open WhirEtaTransfer (Frame bad extra gaps filter_size unbatch)
open WhirAuxLinear (count)
open WhirPriorScalars (rate)

theorem good_count (f : Frame) : (univ.filter (bad f)).card ≤ 2^71 := by
  obtain ⟨e,sz,h⟩ := auxiliary f.xs f.words f.distinct (extra f.weights f.claims)
    (fun r => count (gaps f.weights f.claims r))
  apply filter_size _ e _ sz
  intro z he hn
  apply hn
  intro p dp many eq
  obtain ⟨r,dr,er,exactSet,out⟩ := h z he p (by omega) many
  change p = join r z at er
  rw [er] at eq
  refine ⟨r,fun j => by have := dr j; omega,?_,unbatch _ _ _ _ out eq⟩
  refine many.trans (card_le_card ?_)
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _,(exactSet i).mp (mem_filter.mp hi).2⟩


theorem numeric (q : ℕ) : rate q (2^71) ≤ (q : ENNReal) * (1 / 2^184) := by
  have nz : 0 < WhirParameters.goldExt4Size := by decide +kernel
  unfold rate
  apply mul_le_mul_of_nonneg_left _ bot_le
  rw [ENNReal.div_le_iff (by positivity) (by finiteness),mul_comm (1 / 2^184 : ENNReal),
    ← mul_div_assoc,mul_one]
  rw [ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (by finiteness))]
  exact_mod_cast (show (2^71)*2^184 ≤ WhirParameters.goldExt4Size by decide +kernel)

end
end FormalProof4FHE.HasteBoots.WhirHonestWorkEta
