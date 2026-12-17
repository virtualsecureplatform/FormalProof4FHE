import FormalProof4FHE.LWE.GSWOneCircularMaskCellArithmetic
import FormalProof4FHE.LWE.GSWOneCircularSpanMoment

/-! # Two fresh challenge columns sharing one ordinary auxiliary table -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.MaskCell.Block.TableGame.Shared
open Extrapolate Prediction Restriction GSWQuadraticPreimage GSWSelfKey GSWSampling
open Reorder.Block.Fixed Reorder.Block.Fixed.Circuit BoundedMoment

variable {q d m : ℕ} [NeZero q] (χ : ProbComp (ZMod q))
local notation "Raw" j:arg => BatchTranscript (ZMod q) d j
local notation "Base" => Raw m
local notation "One" => Raw 1
local notation "Full" => Raw (m+2)
local notation "Test" => (Base → One → ProbComp Bool)

theorem split_two (s : Bits d) (K : One → One → ProbComp Bool) :
    evalDist (Twin.fixed χ 2 s >>= Twin.run K) =
      evalDist (do
        let x ← Twin.fixed χ 1 s
        let y ← Twin.fixed χ 1 s
        K x y) := by
  have hs := SharedRandomness.evalDist_bind_eq_of_evalDist_eq
    (TwoBlock.split_real_evalDist d 1 1 (pure s) binaryEmbed χ)
    (fun x ↦ Function.uncurry K (TwoBlock.toTranscriptPair x))
  simp only [LearningWithErrors.distr, TwoBlock.problem, TwoBlock.heterogeneousProblem,
    embeddedBatchProblem, bind_assoc, pure_bind] at hs
  simp only [Twin.fixed,bind_assoc,pure_bind]
  refine hs.trans ?_
  rw [evalDist_bind, ← FiniteProduct.evalDist_independent_uniform_product, ← evalDist_bind]
  simp only [bind_assoc,pure_bind]
  refine evalDist_bind_congr' _ fun A ↦ ?_
  rw [evalDist_bind_bind_swap]
  rfl

def run (A B : Test) := Joint.run (fun x ↦ Twin.run (both (A x) (B x)))

theorem real (A B : Test) :
    evalDist (LearningWithErrors.distr (binary d (m+2) χ) >>= run A B) =
      evalDist (Pair.instanceDraw d m χ >>= fun x ↦ do
        let u ← Twin.fixed χ 1 x.1
        let v ← Twin.fixed χ 1 x.1
        both (A x.2) (B x.2) u v) := by
  rw [run,Joint.real]
  simp only [Pair.instanceDraw,bind_assoc,pure_bind]
  refine evalDist_bind_congr' _ fun s ↦ ?_
  simp only [Twin.fixed,bind_assoc,pure_bind]
  refine evalDist_bind_congr' _ fun X ↦ ?_
  refine evalDist_bind_congr' _ fun f ↦ ?_
  let Y := (X, vecMul (binaryEmbed s) X + f)
  simpa only [Twin.fixed,bind_assoc,pure_bind] using! split_two χ s (both (A Y) (B Y))

theorem uniform (A B : Test) :
    evalDist (LearningWithErrors.uniformDistr (binary d (m+2) χ) >>= run A B) =
      evalDist (do
        let x ← $ᵗ Base
        let u ← $ᵗ One
        let v ← $ᵗ One
        both (A x) (B x) u v) := by
  rw [run,Joint.uniform,show LearningWithErrors.uniformDistr (binary d m χ) = ($ᵗ Base) from
    AffineCircular.ordinary_uniformDistr_eq_uniformSample _ _ _ _ _]
  exact evalDist_bind_congr' _ fun x ↦ Twin.uniform χ (both (A x) (B x))

noncomputable def acceptance (A : Test) (x : Bits d × Base) :=
  score (Twin.fixed χ 1 x.1) (A x.2)

noncomputable def gap (A B : Test) :=
  delta (LearningWithErrors.distr (binary d (m+2) χ))
    (LearningWithErrors.uniformDistr (binary d (m+2) χ)) (run A B)

theorem cross_eq (A B : Test) :
    gap χ A B = expectation (Pair.instanceDraw d m χ)
      (fun x ↦ acceptance χ A x * acceptance χ B x) -
      expectation ($ᵗ Base) (fun x ↦ score ($ᵗ One) (A x) * score ($ᵗ One) (B x)) := by
  unfold gap delta score
  rw [probOutput_congr rfl (real χ A B),probOutput_congr rfl (uniform χ A B)]
  rw [probOutput_bind_eq_sum_fintype,probOutput_bind_eq_sum_fintype ($ᵗ Base)]
  simp only [ENNReal.toReal_sum (fun _ _ ↦ ENNReal.mul_ne_top probOutput_ne_top probOutput_ne_top),
    ENNReal.toReal_mul,both_score]
  rfl

theorem square (A B : Test) (hu : ∀ x, score ($ᵗ One) (A x) = score ($ᵗ One) (B x))
    (b : ℝ) (ha : |gap χ A A| ≤ b) (hab : |gap χ A B| ≤ b) (hb : |gap χ B B| ≤ b) :
    expectation (Pair.instanceDraw d m χ)
      (fun x ↦ (acceptance χ A x - acceptance χ B x)^2) ≤ 4*b := by
  simp only [cross_eq,hu] at ha hab hb
  simp_rw [sub_sq, sq, mul_assoc, expectation_add, SquaredBias.expectation_sub, expectation_const_mul]
  linarith only [le_of_abs_le ha,le_of_abs_le hb,(abs_le.mp hab).1]

open Arithmetic GSWStoredSecurityView
variable {n w b : ℕ} (a : ℕ) (g : GSWGadget.Parameters q) (p : ℕ)
  (E : Fin d ⊕ Fin (n-d) ≃ Fin n) (D : Observer g n p)
local notation "N" => d.choose 2
local notation "M" => errorCount g n p
local notation "Tri" => Raw (d.choose 2)
local notation "Out" => BatchTranscript (ZMod q) n M

def read (j : Fin N → Fin m) (L : Tri) (t : Recycle.Coins N M)
    (i : Fin M) (z : Out) (x : Base) (u : One) :=
  D (storeTranscript g (Reorder.Block.Fixed.pad E (combineSample E a g p t i
    (fun k ↦ u.1 k 0) (u.2 0) (Arithmetic.select j L x)) + z))

variable (j : Fin (d.choose 2) → Fin m)
  (L : BatchTranscript (ZMod q) d (d.choose 2))
  (t : Recycle.Coins (d.choose 2) (errorCount g n p)) (i : Fin (errorCount g n p))
  (z : BatchTranscript (ZMod q) n (errorCount g n p)) (y : ZMod q)
local notation "K" => read a g p E D j L t i

theorem null (x : Base) :
    score ($ᵗ One) (K z x) = score ($ᵗ One) (K (z + (0,unitAt i y)) x) := by
  let V := Equiv.addRight ((0,fun _ ↦ y) : One)
  unfold score
  congr 1
  apply probOutput_congr rfl
  conv_lhs => rw [← evalDist_bind_bijective_uniform_cross V V.bijective]
  refine evalDist_bind_congr' _ fun u ↦ ?_
  have hu : unitAt i (u.2 0 + y) = unitAt i (u.2 0) + unitAt i y := by
    funext k
    by_cases h : k = i <;> simp [unitAt,h]
  simp only [read,V,Equiv.coe_addRight,combineSample,inject,Prod.fst_add,Prod.snd_add,
    add_zero,Pi.add_apply,hu]
  congr 1
  apply congrArg D
  apply congrArg (storeTranscript g)
  apply Prod.ext
  · simp only [Reorder.Block.Fixed.pad,Prod.fst_add,add_zero]
  simp only [Reorder.Block.Fixed.pad,Prod.snd_add]
  abel

theorem pair_size (hq : q = 2^w) (z' : Out) (hd : Mixture (stored g p n w) D b) :
    Mixture (batch q d (m+2) w) (run (K z) (K z'))
      (2*(countGates n d M w (adder w) 0+b)+1) := by
  let J := Fin.castAdd 2 ∘ j
  let H := view a g p E J L (Fin.natAdd m 0) t i z
  let G := view a g p E J L (Fin.natAdd m 1) t i z'
  have he (x : Full) : run (K z) (K z') x = both D D (H x) (G x) := rfl
  obtain ⟨I,inst,c,f,hc,ht,hf,hf'⟩ := hd
  refine ⟨I × I,inferInstance, fun u ↦ c u.1 * c u.2,
    fun u x ↦ f u.1 (H x) && f u.2 (G x), fun u ↦ mul_nonneg (hc _) (hc _),?_,?_,?_⟩
  · rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum,ht,mul_one]
  · have hp (u : I) (r : Fin (m+2)) (v : Out) :
        Builds (batch q d (m+2) w) {f u ∘ view a g p E J L r t i v}
          (countGates n d M w (adder w) 0+b) := by
      have hh := (hf u).subst (view a g p E J L r t i v)
      rw [show pull (view a g p E J L r t i v) {f u} =
        {f u ∘ view a g p E J L r t i v} from Set.image_singleton] at hh
      exact .series (view_size hq a g p E J L r t i v) hh
    intro u
    rw [two_mul]
    exact combine (hp u.1 (Fin.natAdd m 0) z) (hp u.2 (Fin.natAdd m 1) z') (· && ·)
  · intro x
    rw [he,both_eq,hf',hf',Fintype.sum_prod_type,Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [and_eq]
    ring

noncomputable def response (x : Bits d × Base) :=
  acceptance χ (K z) x - acceptance χ (K (z + (0,unitAt i y))) x

theorem finite_bound (hq : q = 2^w) (hd : Mixture (stored g p n w) D b)
    (β : ℝ) (hh : ∀ f : Full → Bool,
      Builds (batch q d (m+2) w) {f} (2*(countGates n d M w (adder w) 0+b)+1) →
      LearningWithErrors.realAdvantage (binary d (m+2) χ) (fun x ↦ pure (f x)) ≤ β) :
    expectation (Pair.instanceDraw d m χ)
      (fun x ↦ (response χ a g p E D j L t i z y x)^2) ≤ 4*β := by
  have h (l r : Out) : |gap χ (K l) (K r)| ≤ β := by
    let T := binary d (m+2) χ
    obtain ⟨f,hf,he⟩ := fix _ (pair_size a g p E D j L t i l hq r hd)
      (LearningWithErrors.distr T) (LearningWithErrors.uniformDistr T)
    refine he.trans ?_
    have ht := hh f hf
    rw [advantage_eq_boolDistAdvantage] at ht
    exact ht
  exact square χ _ _ (null a g p E D j L t i z y) β (h _ _) (h _ _) (h _ _)

theorem select_bound {α : Type} [Fintype α] (X : ProbComp α) {r : ℕ}
    (f : Fin r → α → ℝ) (pick : α → Fin r) (β : ℝ)
    (h : ∀ u, expectation X (fun x ↦ (f u x)^2) ≤ β) :
    expectation X (fun x ↦ |f (pick x) x|) ≤ Real.sqrt (r*β) := by
  let g := fun x ↦ |f (pick x) x|
  let μ := expectation X g
  have hv : μ^2 ≤ expectation X (fun x ↦ (g x)^2) := by
    have hs := Span.mono_E X (f := fun _ ↦ 0)
      (g := fun x ↦ (g x)^2 + (-2*μ)*g x + μ^2)
      (fun x ↦ by nlinarith [sq_nonneg (g x - μ)])
    rw [expectation_const,expectation_quadratic] at hs
    change 0 ≤ expectation X (fun x ↦ (g x)^2) + (-2*μ)*μ + μ^2 at hs
    linarith
  apply Real.le_sqrt_of_sq_le
  refine hv.trans ?_
  simp only [g,sq_abs]
  refine le_trans (b := expectation X (fun x ↦ ∑ u, (f u x)^2)) ?_ ?_
  · exact Span.mono_E X fun x ↦ Finset.single_le_sum (f := fun u ↦ (f u x)^2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (pick x))
  rw [Span.sum_E X (fun u x ↦ (f u x)^2)]
  exact (Finset.sum_le_sum (fun u _ ↦ h u)).trans (by simp [nsmul_eq_mul])

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

def auxCount (k : ℕ) := count k + count k - 2

theorem aux_eq (k : ℕ) : auxCount k + 2 = count k + count k := by
  have h : 0 < count k := by unfold count errorCount publicSamples; omega
  unfold auxCount
  omega

noncomputable def size (P : Polynomial ℕ) := 2 * (gateBound + P) + 1

variable {r : ℕ → ℕ} (P : Polynomial ℕ)

theorem uniform_square (hr : ∀ k, r k ≤ dimension k) (hl : Hard r) :
    ∃ ε : ℕ → ℝ, negligible (fun k ↦ ENNReal.ofReal (ε k)) ∧
      ∀ k (D : ViewObserver k), Within P k D → ∀ (E : LayoutAt r k)
        (j : Fin ((r k).choose 2) → Fin (auxCount k))
        (L : BatchTranscript (ZMod (modulus k)) (r k) ((r k).choose 2))
        (t : Recycle.Coins ((r k).choose 2) (count k)) (i : Fin (count k))
        (z : BatchTranscript (ZMod (modulus k)) (dimension k) (count k)) (y : ZMod (modulus k)),
        expectation (Pair.instanceDraw (r k) (auxCount k) (narrow k)) (fun x ↦
          (response (narrow k) (cutoff k) (native k) (publicSamples k) E D j L t i z y x)^2)
          ≤ ε k := by
  choose f hf hmax using maximum r (size P)
  let b := fun k ↦ Reorder.Block.Fixed.Circuit.cost r k (f k)
  refine ⟨fun k ↦ 4*b k,?_,?_⟩
  · refine negligible_of_le ?_ (negligible_polynomial_mul (hl (size P) f hf) 4)
    intro k
    rw [Polynomial.eval_ofNat,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      Nat.cast_ofNat]
  intro k D hd E j L t i z y
  apply finite_bound _ _ _ _ _ _ _ _ _ _ _ _
    (show modulus k = 2^width k by unfold modulus width; rfl) hd
  rw [aux_eq]
  intro v hv
  apply hmax k v
  apply hv.budget
  rw [size,Polynomial.eval_add,Polynomial.eval_one,Polynomial.eval_mul,
    Polynomial.eval_ofNat,Polynomial.eval_add]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_right
    (polynomial k (hr k)) _)) _

/-- Translating the masks and the corresponding noiseless bodies fixes the joint
law, including the secret. -/
def move (V : Masks q d m) (x : Bits d × Base) : Bits d × Base :=
  (x.1,x.2.1 + V,x.2.2 + vecMul (binaryEmbed x.1) V)

theorem move_law (V : Masks q d m) :
    evalDist (move V <$> Pair.instanceDraw d m χ) = evalDist (Pair.instanceDraw d m χ) := by
  simp only [Pair.instanceDraw,map_eq_bind_pure_comp,Function.comp_def,bind_assoc,pure_bind]
  refine evalDist_bind_congr' _ fun s ↦ ?_
  let T := Equiv.addRight V
  conv_rhs => rw [← evalDist_bind_bijective_uniform_cross T T.bijective]
  refine evalDist_bind_congr' _ fun A ↦ ?_
  refine evalDist_bind_congr' _ fun f ↦ ?_
  simp only [move,T,Equiv.coe_addRight,vecMul_add,add_right_comm (vecMul (binaryEmbed s) A)]

def payload (s : Bits d) := L.2 - vecMul (binaryEmbed s) L.1

theorem normalize (hj : Function.Injective j) :
    expectation (Pair.instanceDraw d m χ)
      (fun x ↦ (response χ a g p E D j (0,payload L x.1) t i z y x)^2) =
    expectation (Pair.instanceDraw d m χ)
      (fun x ↦ (response χ a g p E D j L t i z y x)^2) := by
  classical
  let V : Masks q d m := fun r ↦ Function.extend j (L.1 r) (fun _ ↦ 0)
  have hv (r u) : V r (j u) = L.1 r u := hj.extend_apply _ _ _
  have he (x : Bits d × Base) : Arithmetic.select j (0,payload L x.1) (move V x).2 =
      Arithmetic.select j L x.2 := by
    apply Prod.ext
    · ext r u
      simp [Arithmetic.select,move,hv]
    funext u
    have hm : vecMul (binaryEmbed x.1) V (j u) =
        vecMul (binaryEmbed x.1) L.1 u := by simp [vecMul,dotProduct,hv]
    simp only [Arithmetic.select,move,payload,Pi.add_apply,Pi.sub_apply,hm]
    abel
  conv_lhs => rw [← expectation_congr_evalDist (move_law χ V),expectation_map]
  apply congrArg (expectation _)
  funext x
  have hk (v : Out) : read a g p E D j (0,payload L x.1) t i v (move V x).2 =
      read a g p E D j L t i v x.2 := by
    funext u
    simp only [read,he]
  simp only [response,acceptance,show (move V x).1 = x.1 from rfl,hk]

abbrev Context (r : ℕ → ℕ) (k : ℕ) := Bits (r k) ×
  BatchTranscript (ZMod (modulus k)) (r k) (auxCount k)

abbrev TableAt (r : ℕ → ℕ) (k : ℕ) :=
  BatchTranscript (ZMod (modulus k)) (r k) ((r k).choose 2)

theorem adaptive {u : ℕ} (hj : Function.Injective j) (L : Fin u → Tri)
    (pick : Bits d × Base → Fin u) (β : ℝ)
    (h : ∀ v, expectation (Pair.instanceDraw d m χ)
      (fun x ↦ (response χ a g p E D j (L v) t i z y x)^2) ≤ β) :
    expectation (Pair.instanceDraw d m χ) (fun x ↦
      |response χ a g p E D j (0,payload (L (pick x)) x.1) t i z y x|) ≤ Real.sqrt (u*β) :=
  select_bound (Pair.instanceDraw d m χ)
    (fun v x ↦ response χ a g p E D j (0,payload (L v) x.1) t i z y x) pick β
    (fun v ↦ (normalize χ a g p E D j (L v) t i z y hj).le.trans (h v))

theorem menu (Q : Polynomial ℕ) (hr : ∀ k, r k ≤ dimension k) (hl : Hard r) :
    ∃ ε : ℕ → ℝ, negligible (fun k ↦ ENNReal.ofReal (ε k)) ∧
      ∀ k (D : ViewObserver k), Within P k D → ∀ (E : LayoutAt r k)
        (j : Fin ((r k).choose 2) → Fin (auxCount k)), Function.Injective j →
      ∀ (L : Fin (Q.eval k) → TableAt r k)
        (pick : Context r k → Fin (Q.eval k))
        (t : Recycle.Coins ((r k).choose 2) (count k)) (i : Fin (count k))
        (z : BatchTranscript (ZMod (modulus k)) (dimension k) (count k)) (y : ZMod (modulus k)),
        expectation (Pair.instanceDraw (r k) (auxCount k) (narrow k)) (fun x ↦
          |response (narrow k) (cutoff k) (native k) (publicSamples k) E D j
            (0,payload (L (pick x)) x.1) t i z y x|) ≤ ε k := by
  obtain ⟨b,hb,hu⟩ := uniform_square P hr hl
  refine ⟨fun k ↦ Real.sqrt (((Q.eval k : ℕ) : ℝ) * b k),?_,?_⟩
  · refine SearchFiber.decay_of_square _ (fun _ ↦ Real.sqrt_nonneg _) ?_
    refine negligible_of_le ?_ (negligible_polynomial_mul hb Q)
    intro k
    by_cases h : 0 ≤ ((Q.eval k : ℕ) : ℝ) * b k
    · rw [Real.sq_sqrt h, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    · simp [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge h)]
  intro k D hd E j hj L pick t i z y
  exact adaptive (narrow k) (cutoff k) (native k) (publicSamples k) E D j t i z y hj L
    pick (b k) (fun u ↦ hu k D hd E j (L u) t i z y)

/-- The selector may choose which stars to retain after observing the table. -/
def part (s u : Bits d) : Recycle.Vec q N :=
  fun c ↦ if u (Half.pair c).1 || u (Half.pair c).2 then Triangle.signal a s c else 0

def record (s u : Bits d) : Bits d := fun k ↦ s k && u k

def tangent (b : Bits d) : Tri :=
  (Tangent.slope a (-binaryEmbed b), Tangent.outer a (-binaryEmbed b))

omit [NeZero q] in
theorem exact_part (s u : Bits d) :
    payload (q := q) (tangent a (record s u)) s = part a s u := by
  have he := Tangent.phase (q := q) a s (-binaryEmbed (record s u))
  unfold payload tangent
  simp only [← he]
  rw [add_assoc,add_sub_cancel_left]
  funext c
  obtain ⟨i,j,h,rfl⟩ := Triangle.covers c
  simp only [part,Tangent.outer,Half.pair_rank,Triangle.signal_rank,Pi.add_apply,Pi.neg_apply]
  cases hi : u i <;> cases hj : u j <;> simp [record,binaryEmbed,hi,hj]

theorem enough (k : ℕ) (hd : d ≤ dimension k) : d.choose 2 ≤ auxCount k := by
  have hl : 0 < (native k).levels := by simp [native,scale]
  have hn : dimension k ^ 2 ≤ dimension k * ((dimension k + 1) * (native k).levels) := by
    rw [sq]
    exact Nat.mul_le_mul_left _ ((Nat.le_succ _).trans
      (Nat.le_mul_of_pos_right _ hl))
  have ht := (Nat.choose_le_pow d 2).trans (Nat.pow_le_pow_left hd 2)
  unfold auxCount count errorCount publicSamples
  omega

def slots (k : ℕ) (hd : d ≤ dimension k) := Fin.castLE (enough k hd)

theorem retained (Q : Polynomial ℕ) (hr : ∀ k, r k ≤ dimension k) (hl : Hard r) :
    ∃ ε : ℕ → ℝ, negligible (fun k ↦ ENNReal.ofReal (ε k)) ∧
      ∀ k (D : ViewObserver k), Within P k D → ∀ (E : LayoutAt r k)
        (u : Context r k → Bits (r k))
        (b : Fin (Q.eval k) → Bits (r k)) (pick : Context r k → Fin (Q.eval k)),
        (∀ x, b (pick x) = record x.1 (u x)) →
      ∀ (t : Recycle.Coins ((r k).choose 2) (count k)) (i : Fin (count k))
        (z : BatchTranscript (ZMod (modulus k)) (dimension k) (count k)) (y : ZMod (modulus k)),
        expectation (Pair.instanceDraw (r k) (auxCount k) (narrow k)) (fun x ↦
          |response (narrow k) (cutoff k) (native k) (publicSamples k) E D (slots k (hr k))
            (0,part (cutoff k) x.1 (u x)) t i z y x|) ≤ ε k := by
  obtain ⟨ε,he,hu⟩ := menu P Q hr hl
  refine ⟨ε,he,?_⟩
  intro k D hd E u b pick hp t i z y
  have hj : Function.Injective (slots k (hr k)) :=
    fun _ _ ha ↦ Fin.ext (congrArg (Fin.val (n := auxCount k)) ha)
  have h := hu k D hd E _ hj (fun v ↦ tangent (cutoff k) (b v)) pick t i z y
  simp only [hp,exact_part] at h
  exact h

/-- Encode the chosen subset number and the bits it covers. -/
def marked {l : ℕ} (I : Fin l → Fin d) : Bits d := by
  classical
  exact fun i ↦ decide (i ∈ Set.range I)

theorem encode {X : Type} {l u v : ℕ} (s : X → Bits d)
    (I : Fin u → Fin l → Fin d) (pick : X → Fin u) (hv : u * 2^l ≤ v) :
    ∃ (b : Fin v → Bits d) (p : X → Fin v),
      ∀ x, b (p x) = record (s x) (marked (I (pick x))) := by
  classical
  have hc : Fintype.card (Fin u × Bits l) ≤ v := by
    simpa [Bits,Fintype.card_fun] using hv
  let enc := (Fintype.equivFin (Fin u × Bits l)).toEmbedding.trans (Fin.castLEEmb hc)
  let unpack := fun t : Fin u × Bits l ↦ Function.extend (I t.1) t.2 (fun _ ↦ false)
  let word := fun x ↦ (pick x,s x ∘ I (pick x))
  refine ⟨Function.extend enc unpack (fun _ _ ↦ false),fun x ↦ enc (word x),?_⟩
  intro x
  rw [enc.injective.extend_apply]
  funext i
  by_cases hi : ∃ j, I (pick x) j = i
  · simp only [unpack,word,Function.extend,hi,↓reduceDIte,Function.comp_apply,
      Classical.choose_spec hi,record,marked,Set.mem_range]
    simp
  · simp [unpack,word,hi,record,marked,Set.mem_range]

theorem adaptive_stars (Q : Polynomial ℕ) (hr : ∀ k, r k ≤ dimension k) (hl : Hard r) :
    ∃ ε : ℕ → ℝ, negligible (fun k ↦ ENNReal.ofReal (ε k)) ∧
      ∀ k (D : ViewObserver k), Within P k D → ∀ (E : LayoutAt r k)
        (u l : ℕ) (I : Fin u → Fin l → Fin (r k))
        (pick : Context r k → Fin u), u * 2^l ≤ Q.eval k →
      ∀ (t : Recycle.Coins ((r k).choose 2) (count k)) (i : Fin (count k))
        (z : BatchTranscript (ZMod (modulus k)) (dimension k) (count k)) (y : ZMod (modulus k)),
        expectation (Pair.instanceDraw (r k) (auxCount k) (narrow k)) (fun x ↦
          |response (narrow k) (cutoff k) (native k) (publicSamples k) E D (slots k (hr k))
            (0,part (cutoff k) x.1 (marked (I (pick x)))) t i z y x|) ≤ ε k := by
  obtain ⟨ε,he,hu⟩ := retained P Q hr hl
  refine ⟨ε,he,?_⟩
  intro k D hd E u l I pick h
  obtain ⟨b,p,hp⟩ := encode (fun x : Context r k ↦ x.1) I pick h
  exact hu k D hd E (fun x ↦ marked (I (pick x))) b p hp

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.MaskCell.Block.TableGame.Shared
