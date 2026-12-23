import FormalProof4FHE.LWE.GSWOneCircularSwitchSlice

/-! # Full-key reflections with an arbitrary selection of crossing pairs -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Partial
open Restriction GSWSelfKey GSWSampling Prediction Extrapolate Orbit

variable {q n d : ℕ} [NeZero q]

def select (A E : Flags n) (t : Bits n) : Flags n :=
  fun u ↦ if E u then toggle A t u else A u

def covers (H : Bits n) (E : Flags n) : Prop :=
  ∀ u, H (Half.pair u).1 = true → H (Half.pair u).2 = true → E u = true

def base (H : Bits n) (A E : Flags n) (y : Bits n) : Pivots q n :=
  fun u ↦ if E u || H (Half.pair u).1 then 0
    else if y (Half.pair u).1 && A u then -1 else 0

def linearPart (H : Bits n) (A E : Flags n) (y : Bits n) (i : Fin n) : Pivots q n :=
  fun u ↦ if E u then slope (toggle A y) i u
    else if H (Half.pair u).1 then
      if i = (Half.pair u).1 then (if xor (y (Half.pair u).2) (A u) then 1 else 0) else 0
    else if i = (Half.pair u).2 then
      (if y (Half.pair u).1 then (if A u then -1 else 1) else 0) else 0

variable (H : Bits n) (A E : Flags n)

omit [NeZero q] in
theorem affine (hc : covers H E) (s t : Bits n) (ht : ∀ i, H i = false → t i = false) :
    base (q := q) H A E (Parity.combine s t) -
      (∑ i, (binaryEmbed s i : ZMod q) • linearPart H A E (Parity.combine s t) i) =
      products (select A E t) s := by
  funext u
  by_cases he : E u = true
  · have h := congrFun (Switch.combine (q := q) A s (Parity.combine s t)) u
    rw [show Parity.combine s (Parity.combine s t) = t by funext i; simp [Parity.combine]] at h
    simpa [select,base,linearPart,he,Finset.sum_apply,products] using h.symm
  have hf := Bool.eq_false_iff.mpr he
  let i := (Half.pair u).1
  let j := (Half.pair u).2
  by_cases hi : H i = true
  · have hj : H j = false := Bool.eq_false_iff.mpr fun h ↦ he (hc u hi h)
    have htj := ht j hj
    simp only [i,j] at hi htj
    simp [base,linearPart,select,hf,hi,Finset.sum_apply,products,Parity.combine,htj,
      mul_ite,Finset.sum_ite_eq']
  · have hfi := Bool.eq_false_iff.mpr hi
    have hti := ht i hfi
    simp only [i] at hfi hti
    simp only [base,linearPart,select,hf,hfi,Finset.sum_apply,products,Parity.combine,hti,
      Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Bool.false_or,Bool.xor_false,ite_false,
      Bool.false_eq_true,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    simp only [binaryEmbed]
    cases s (Half.pair u).1 <;> cases s (Half.pair u).2 <;> cases A u <;>
      simp

variable (g : GSWGadget.Parameters q) (p : ℕ)
local notation "M" => errorCount g n p
local notation "Raw" => BatchTranscript (ZMod q) n M

def translation (y : Bits n) : Raw :=
  (fun i ↦ Orbit.spread (whole n) g p (linearPart H A E y i),Orbit.spread (whole n) g p (base H A E y))

theorem exact (hc : covers H E) (s t : Bits n) (ht : ∀ i, H i = false → t i = false) :
    phase g p (translation H A E g p (Parity.combine s t)) s =
      gamePhase (select A E t) g p (whole n) s := by
  have h := congrArg (Corner.linear (whole n) g p) (affine (q := q) H A E hc s t ht)
  simp only [map_sub,map_sum,map_smul] at h
  refine Eq.trans ?_ h
  rw [phase,translation]
  congr 1
  funext j
  rw [Finset.sum_apply]
  rfl

variable (e : Fin d ⊕ Fin (n-d) ≃ Fin n) (χ : ProbComp (ZMod q)) (D : Observer g n p)

def block : Bits n := fun i ↦ (e.symm i).isLeft

def labels (t : Bits d) := join e Bool (t,Parity.emptyBits)

theorem support (t : Bits d) (i : Fin n) (h : block e i = false) : labels e t i = false := by
  obtain ⟨v,rfl⟩ := e.surjective i
  cases v <;> simp_all [block,labels,join,Parity.emptyBits]

theorem subcube (hc : covers (block e) E) {ε : ℝ} (h : Controlled g p e χ D ε) :
    (𝔼 t : Bits d, |gapAt g p D (whole n) χ
      (gamePhase (select A E (labels e t)) g p (whole n))|) ≤ ε := by
  have he (t : Bits d) : gamePhase (select A E (labels e t)) g p (whole n) =
      fun s ↦ phase g p (translation (block e) A E g p (Parity.combine s (labels e t))) s := by
    funext s
    exact (exact (block e) A E g p hc s _ (support e t)).symm
  simp only [he,gap_formula]
  refine le_trans (Finset.expect_le_expect fun _ _ ↦ Finset.abs_expect_le _ _) ?_
  rw [Finset.expect_comm]
  refine Finset.expect_le Finset.univ_nonempty fun b _ ↦ ?_
  refine le_trans (Finset.expect_le_expect fun _ _ ↦ Finset.abs_expect_le _ _) ?_
  rw [Finset.expect_comm]
  refine Finset.expect_le Finset.univ_nonempty fun B _ ↦ ?_
  refine le_trans (Finset.expect_le_expect fun _ _ ↦ Finset.abs_expect_le _ _) ?_
  exact diagonal g p e χ D h _ (fun y ↦ translation (block e) A E g p y -
    correction g p (whole n) b) Parity.emptyBits

noncomputable def response (t : Bits d) :=
  score (real g n p χ) (D ∘ publicMap g p (whole n) (select A E (labels e t))) -
    score (zero g n p χ) D

theorem distance (hc : covers (block e) E) (R rounds : ℕ) {ε : ℝ}
    (h : Controlled g p e (UniformInterval.sample q R rounds) D ε) :
    (𝔼 t : Bits d, |response A E g p e (UniformInterval.sample q R rounds) D t|) ≤
      ε + 2 * ((M:ℝ) * (1/2:ℝ)^rounds) := by
  refine le_trans ?_ (add_le_add (subcube A E g p e _ D hc h) le_rfl)
  rw [← Finset.expect_const (s := (Finset.univ : Finset (Bits d))) Finset.univ_nonempty
    (2 * ((M:ℝ) * (1/2:ℝ)^rounds)), ← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun t _ ↦ ?_
  rw [add_comm,response]
  exact (abs_sub_le _ _ _).trans (add_le_add (transfer _ _ _ _ _ _ _) le_rfl)

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

theorem uniform {r : ℕ → ℕ} (P : Polynomial ℕ) (hl : Hard r) :
    ∃ ε : ℕ → ℝ, negligible (fun k ↦ ENNReal.ofReal (ε k)) ∧
      ∀ k (L : ViewObserver k), Within P k L → ∀ (u : LayoutAt r k)
        (a v : Flags (dimension k)), covers (block u) v →
        (𝔼 t, |response a v (native k) (publicSamples k) u (fresh k) L t|) ≤ ε k := by
  obtain ⟨ε,hε,h⟩ := uniform_menu P 1 hl
  have he : negligible (fun k ↦ ENNReal.ofReal (2 * ((count k:ℝ) * (1/2:ℝ)^retries k))) := by
    refine negligible_of_le ?_
      (negligible_polynomial_mul DiscreteGaussianTail.half_pow_negligible (2 * rowPolynomial))
    intro k
    rw [Polynomial.eval_mul, Polynomial.eval_ofNat, rowPolynomial_eval, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), Nat.cast_mul 2, Nat.cast_ofNat, mul_assoc]
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
    unfold retries scale
    nlinarith
  refine ⟨_,negligible_ofReal_add hε he,?_⟩
  intro k L hd u a v hc
  apply distance _ _ _ _ _ _ hc
  intro x T
  exact h k L hd u (fun _ ↦ x) (fun _ ↦ T) (fun _ ↦ ⟨0,by simp⟩)

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Partial
