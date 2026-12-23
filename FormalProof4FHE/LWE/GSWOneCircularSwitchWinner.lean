import FormalProof4FHE.LWE.GSWOneCircularSwitchAdaptive

/-! # Choosing the strongest affine replacement by local stability -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Separate.Cube.Adaptive.Winner
open Restriction GSWSelfKey GSWSampling Prediction Extrapolate Interaction

variable {q n d m : ℕ} [NeZero q]

def exits (S : Finset (Bits d)) (x : Bits d) :=
  Finset.univ.filter fun j ↦ Prediction.toggle j x ∉ S

theorem size (S : Finset (Bits d)) (h : S.Nonempty) (l : ℕ)
    (hs : ∀ x ∈ S, (exits S x).card ≤ l) : 2^d ≤ 2^l * S.card := by
  induction S using Finset.strongInductionOn generalizing l with
  | _ S ih =>
    obtain ⟨x,hx⟩ := h
    by_cases he : ∀ y ∈ S, y = x
    · have ha : exits S x = Finset.univ := by
        ext j
        simp only [exits,Finset.mem_filter,Finset.mem_univ,true_and]
        simp only [iff_true]
        intro hj
        have ht := congrFun (he _ hj) j
        cases hb : x j <;> simp [Prediction.toggle,hb] at ht
      have hh := hs x hx
      rw [ha,Finset.card_univ,Fintype.card_fin] at hh
      exact (Nat.pow_le_pow_right (by decide : 0 < 2) hh).trans
        (Nat.le_mul_of_pos_right _ (Finset.card_pos.mpr ⟨_,hx⟩))
    push Not at he
    obtain ⟨y,hy,hne⟩ := he
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hne
    let B := fun b : Bool ↦ S.filter fun z ↦ z j = b
    have hb (b : Bool) : (B b).Nonempty := by
      by_cases hxb : x j = b
      · exact ⟨x,Finset.mem_filter.mpr ⟨hx,hxb⟩⟩
      refine ⟨y,Finset.mem_filter.mpr ⟨hy,?_⟩⟩
      cases b <;> cases hyj : (y j) <;> cases hxj : (x j) <;> simp_all
    have part (b : Bool) : 2^d ≤ 2^(l+1) * (B b).card := by
      have hsub : B b ⊂ S := by
        refine ⟨Finset.filter_subset _ _,fun hbad ↦ ?_⟩
        exact hj (((Finset.mem_filter.mp (hbad hy)).2).trans
          (Finset.mem_filter.mp (hbad hx)).2.symm)
      apply ih _ hsub (hb b)
      intro z hz
      have hz' := Finset.mem_filter.mp hz
      have hin : exits (B b) z ⊆ insert j (exits S z) := by
        intro u hu
        by_cases huj : u = j
        · simp [huj]
        apply Finset.mem_insert_of_mem
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun hmem ↦ ?_⟩
        apply (Finset.mem_filter.mp hu).2
        exact Finset.mem_filter.mpr ⟨hmem,by simp [Prediction.toggle,Ne.symm huj,hz'.2]⟩
      exact (Finset.card_le_card hin).trans ((Finset.card_insert_le _ _).trans
        (Nat.add_le_add_right (hs z hz'.1) _))
    have hc : (B true).card + (B false).card = S.card := by
      simpa [B] using S.card_filter_add_card_filter_not (fun z ↦ z j = true)
    have ha := Nat.add_le_add (part true) (part false)
    rw [← Nat.mul_add,hc,pow_succ] at ha
    nlinarith

variable (L : Fin m → (Fin d ⊕ Fin (n-d) ≃ Fin n)) (select : Bits n → Fin m)
  (l : ℕ)

def cell (i : Fin m) (b : Bits (n-d)) :=
  Finset.univ.filter fun s ↦ select (join (L i) Bool (s,b)) = i

def large (i : Fin m) (b : Bits (n-d)) :=
  2^d ≤ 2^l * (cell L select i b).card

open scoped Classical in
noncomputable def trimmed (R : ℕ) : Choice n d m where
  block := L
  weight i r := if select r = i ∧ large L select l i (((join (L i) Bool).symm r).2)
    then R else 0
  cap i b := if large L select l i b then R else 0
  positive := by intros; split <;> positivity
  dominated := by
    intro i s b
    simp only [Equiv.symm_apply_apply]
    split
    next h => simp [h.2]
    split <;> positivity

theorem charge (R : ℕ) (i : Fin m) (b : Bits (n-d)) :
    (trimmed L select l R).cap i b ≤
      2^l * (R:ℝ) * 𝔼 s, (chosen L select).weight i (join (L i) Bool (s,b)) := by
  have hm : (𝔼 s, (chosen L select).weight i (join (L i) Bool (s,b))) =
      ((cell L select i b).card : ℝ) / 2^d := by
    rw [Fintype.expect_eq_sum_div_card]
    simp [chosen,cell,Bits]
  rw [hm]
  unfold trimmed
  simp only
  split
  next h =>
    have hh : (2:ℝ)^d ≤ 2^l * ((cell L select i b).card:ℝ) := by
      exact_mod_cast (show 2^d ≤ 2^l * (cell L select i b).card from h)
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) R)]
  positivity

theorem budget (R : ℕ) : cost (trimmed L select l R) ≤ 2^l * (R:ℝ) := by
  have he (r : Bits n) : ∑ i, (chosen L select).weight i r = (1:ℝ) := by
    simp [chosen]
  calc
    _ ≤ ∑ i, 𝔼 b, 2^l * (R:ℝ) * 𝔼 s,
        (chosen L select).weight i (join (L i) Bool (s,b)) :=
      Finset.sum_le_sum fun i _ ↦ Finset.expect_le_expect fun b _ ↦ charge L select l R i b
    _ = 2^l * (R:ℝ) * 𝔼 r, ∑ i, (chosen L select).weight i r := by
      rw [Finset.expect_sum_comm,Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [exterior_mean (L i),Finset.mul_expect]
    _ = _ := by simp [he]

theorem sparse (i : Fin m) (b : Bits (n-d)) (h : ¬ large L select l i b)
    (S : Finset (Bits d)) (hn : S.Nonempty) (hs : S ⊆ cell L select i b) :
    ∃ x ∈ S, l < (exits S x).card := by
  by_contra! he
  exact h ((size S hn l he).trans (Nat.mul_le_mul_left _ (Finset.card_le_card hs)))

variable (g : GSWGadget.Parameters q) (p : ℕ) (χ : ProbComp (ZMod q)) (D : Observer g n p)
  (T : Fin m → Bits (n-d) → BatchTranscript (ZMod q) d (errorCount g n p))
  [NeZero m]

noncomputable def value (r : Bits n) (i : Fin m) :=
  |trial (chosen L (fun _ ↦ 0)) g p χ D T i r|

noncomputable def best (r : Bits n) :=
  (Finset.exists_max_image Finset.univ (value L g p χ D T r) Finset.univ_nonempty).choose

theorem maximal (r : Bits n) (i : Fin m) :
    value L g p χ D T r i ≤ value L g p χ D T r (best L g p χ D T r) :=
  (Finset.exists_max_image Finset.univ (value L g p χ D T r)
    Finset.univ_nonempty).choose_spec.2 i (Finset.mem_univ _)

noncomputable def plan (R : ℕ) :=
  trimmed L (best L g p χ D T) l R

theorem unstable (R : ℕ) (r : Bits n)
    (hr : remainder (plan L l g p χ D T R) g p χ D T r ≠ 0)
    (i : Fin m) (hi : |response g p χ D r 0| ≤ (R:ℝ) * value L g p χ D T r i) :
    let f := best L g p χ D T
    let j := f r
    let b := ((join (L j) Bool).symm r).2
    ∀ S ⊆ cell L f j b, S.Nonempty → ∃ x ∈ S, l < (exits S x).card := by
  classical
  intro f j b S hs hn
  apply sparse L f l j b _ S hn hs
  intro h
  let A := plan L l g p χ D T R
  have hw : A.weight j r = (R:ℝ) := by
    change (trimmed L f l R).weight j r = _
    simp only [trimmed]
    exact ite_eq_left (show f r = j ∧ large L f l j b from ⟨rfl,h⟩)
  have ht : |response g p χ D r 0| ≤ total A g p χ D T r := by
    refine hi.trans ((mul_le_mul_of_nonneg_left (maximal L g p χ D T r i)
      (Nat.cast_nonneg R)).trans ?_)
    have hsingle := Finset.single_le_sum
      (f := fun a ↦ A.weight a r * |trial A g p χ D T a r|)
      (fun a _ ↦ mul_nonneg (A.positive a r) (abs_nonneg _)) (Finset.mem_univ j)
    rw [hw] at hsingle
    exact hsingle
  apply hr
  change remainder A g p χ D T r = 0
  simp only [remainder,not_lt.mpr ht,↓reduceIte]

noncomputable def deleted (r : Bits n) (i : Fin m) :=
  response g p χ D r (-Restriction.internal (L i) g p (((join (L i) Bool).symm r).1))

theorem zero_value (r : Bits n) (i : Fin m) :
    value L g p χ D 0 r i = |deleted L g p χ D r i| := by
  simp [value,trial,chosen,phase,deleted]

theorem deletion (R : ℕ) (r : Bits n)
    (hr : remainder (plan L l g p χ D 0 R) g p χ D 0 r ≠ 0) :
    (∀ i, (R:ℝ) * |deleted L g p χ D r i| < |response g p χ D r 0|) ∨
      (let f := best L g p χ D 0
       let j := f r
       let b := ((join (L j) Bool).symm r).2
       ∃ x, f (join (L j) Bool (x,b)) = j ∧
         l < (Finset.univ.filter fun u ↦
           f (join (L j) Bool (Prediction.toggle u x,b)) ≠ j).card) := by
  by_cases ha : ∀ i, (R:ℝ) * |deleted L g p χ D r i| < |response g p χ D r 0|
  · exact Or.inl ha
  right
  push Not at ha
  obtain ⟨i,hi⟩ := ha
  rw [← zero_value] at hi
  let f := best L g p χ D 0
  let j := f r
  let b := ((join (L j) Bool).symm r).2
  have hn : (cell L f j b).Nonempty := by
    refine ⟨((join (L j) Bool).symm r).1,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
    simp [b,j]
  obtain ⟨x,hx,he⟩ := unstable L l g p χ D 0 R r hr i hi _ (Finset.Subset.refl _) hn
  refine ⟨x,(Finset.mem_filter.mp hx).2,?_⟩
  simpa only [exits,cell,Finset.mem_filter,Finset.mem_univ,true_and,ne_eq] using he

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

variable {r a : ℕ → ℕ} [∀ k, NeZero (a k)] {P : Polynomial ℕ}
  (D : ∀ k, ViewObserver k)
  (E : ∀ k, Fin (a k) → (Fin (r k) ⊕ Fin (dimension k - r k) ≃ Fin (dimension k)))
  (V : ∀ k, Fin (a k) → Bits (dimension k - r k) →
    BatchTranscript (ZMod (modulus k)) (r k) (count k))
  (c : ℕ) (R : Polynomial ℕ)

noncomputable def family (k : ℕ) :=
  plan (E k) (c * Nat.log 2 (k+1)) (native k) (publicSamples k) (fresh k)
    (D k) (V k) (R.eval k)

theorem price (k : ℕ) :
    cost (family D E V c R k) ≤ (((Polynomial.X + 1)^c * R).eval k : ℕ) := by
  refine le_trans (budget _ _ _ _) ?_
  rw [Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_X,
    Polynomial.eval_one,Nat.cast_mul,Nat.mul_comm c,pow_mul]
  have hh : (2:ℝ)^Nat.log 2 (k+1) ≤ ((k+1:ℕ):ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (Nat.succ_ne_zero k)
  rw [Nat.cast_pow]
  gcongr

theorem circular_iff (hl : Hard r) (hd : Small D P) :
    negligible (fun k ↦ ENNReal.ofReal
      (advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal (target D (family D E V c R) V k)) :=
  Adaptive.circular_iff D _ V hl hd _ (price D E V c R)

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Separate.Cube.Adaptive.Winner
