import FormalProof4FHE.LWE.GSWOneCircularIntervalCoverGates

/-! # Boolean gate cost of checking a candidate on all stored columns -/

open Matrix OracleComp
open scoped FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.IntervalCover.Circuit.Gates.Validation
open GSWSampling GSWStoredSecurityView GSWMixedStoredView GSWSelfKey
open GSWBinaryRandomization
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

variable {X : Type} {S : Signals X} {q n m w a b : ℕ} [NeZero q]

theorem threshold (hq : q = 2^w) {f : X → ZMod q} (hf : Has S w f a) (t : ℕ) :
    Builds S {fun x ↦ decide (t ≤ (f x).val)} (a+w) := by
  by_cases ht : t = 0
  · simp only [ht,Nat.zero_le,decide_true]
    exact .budget (.constant _ _) (Nat.zero_le _)
  by_cases hb : q ≤ t
  · simp only [show ∀ x, ¬ t ≤ (f x).val from fun x ↦ not_le.mpr ((f x).val_lt.trans_le hb),
      decide_false]
    exact .budget (.constant _ _) (Nat.zero_le _)
  apply Builds.series hf
  have he (x : X) : decide (t ≤ (f x).val) =
      BitVec.carry w (word w (f x)) (BitVec.ofNat w (q-t)) false := by
    rw [BitVec.carry_width]
    have hl := (f x).val_lt
    simp only [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show (f x).val < 2^w by omega),
      Nat.mod_eq_of_lt (show q-t < 2^w by omega), Bool.toNat_false]
    apply decide_eq_decide.mpr
    omega
  simp only [he]
  exact carry (S := Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.wires w f) (fun x ↦ word w (f x)) (BitVec.ofNat w (q-t)) (fun i hi ↦ Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.single ⟨⟨i,hi⟩,rfl⟩) w le_rfl

theorem interval (hq : q = 2^w) {f : X → ZMod q} (hf : Has S w f a) (E : ℕ) :
    Builds S {fun x ↦ decide ((LatticeCrypto.centeredRepr (f x)).natAbs ≤ E)}
      (a+w+(a+w)+1) := by
  have he (x : X) : decide ((LatticeCrypto.centeredRepr (f x)).natAbs ≤ E) =
      ((!decide (E+1 ≤ (f x).val)) || decide (q-E ≤ (f x).val)) := by
    rw [LatticeCrypto.centeredRepr_eq_valMinAbs,ZMod.valMinAbs_def_pos]
    have h := (f x).val_lt
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true,Bool.not_eq_true',decide_eq_true_eq]
    rw [decide_eq_false_iff_not]
    split
    · rw [Int.natAbs_natCast]; omega
    · rw [← Int.natAbs_neg,neg_sub,← Int.ofNat_sub (f x).val_lt.le,Int.natAbs_natCast]; omega
  simp only [he]
  exact combine (threshold hq hf (E+1)) (threshold hq hf (q-E)) fun x y ↦ (!x) || y

theorem every {I : Type} [Fintype I] (P : I → X → Prop) [∀ i, DecidablePred (P i)]
    (h : ∀ i, Builds S {fun x ↦ decide (P i x)} a) :
    Builds S {fun x ↦ decide (∀ i, P i x)} (Fintype.card I * (a+1)) := by
  classical
  suffices ∀ t : Finset I, Builds S {fun x ↦ decide (∀ i ∈ t, P i x)} (t.card*(a+1)) by
    simpa using this Finset.univ
  intro t
  induction t using Finset.induction_on with
  | empty =>
    simp
    exact .constant _ _
  | @insert i t hi ih =>
    have he (x : X) : decide (∀ j ∈ insert i t, P j x) =
        (decide (P i x) && decide (∀ j ∈ t, P j x)) := by simp
    simp only [he,Finset.card_insert_of_notMem hi,Nat.succ_mul]
    exact (combine (h i) ih (· && ·)).budget (by omega)

omit [NeZero q] in
theorem select {f : X → ZMod q} {c : X → Bool} (hc : Builds S {c} b) (hf : Has S w f a) :
    Has S w (fun x ↦ if c x then f x else 0) (w*(b+a+1)) := by
  have ht (i : Fin w) : Builds S {fun x ↦
      (word w (if c x then f x else 0)).getLsbD i.val} (b+a+1) := by
    have h : Builds S {fun x ↦ (word w (f x)).getLsbD i.val} a := by
      simpa only [add_zero] using Builds.series hf
        (.wires (Set.singleton_subset_iff.mpr ⟨i,rfl⟩ :
          {fun x ↦ (word w (f x)).getLsbD i.val} ⊆ Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.wires w f))
    have he (x : X) : (word w (if c x then f x else 0)).getLsbD i.val =
        (if c x then (word w (f x)).getLsbD i.val else (word w (0 : ZMod q)).getLsbD i.val) := by
      cases c x <;> rfl
    simp only [he]
    exact combine hc h fun u v ↦ if u then v else (word w (0 : ZMod q)).getLsbD i.val
  simpa only [Fintype.card_fin] using! bank _ ht

omit [NeZero q] in
theorem term (u : Monomial n) (v : ZMod q) {s : X → Fin n → Bool}
    (hs : ∀ i, Builds S {fun x ↦ s x i} b) :
    Has S w (fun x ↦ v * monomialValue u (binaryEmbed (s x))) (w*(b+b+1+0+1)) := by
  cases u with
  | zero =>
    simp only [monomialValue,mul_zero]
    exact (constant _).budget (Nat.zero_le _)
  | linear i =>
    have he (x : X) : v * monomialValue (.linear i) (binaryEmbed (s x)) =
        if s x i then v else 0 := by
      cases h : s x i <;> simp [monomialValue,binaryEmbed,h]
    simp only [he]
    exact (select (hs i) (constant v)).budget (Nat.mul_le_mul_left _ (by omega))
  | quadratic i j =>
    have he (x : X) : v * monomialValue (.quadratic i j) (binaryEmbed (s x)) =
        if s x i && s x j then v else 0 := by
      cases h : s x i <;> cases l : s x j <;> simp [monomialValue,binaryEmbed,h,l]
    simp only [he]
    exact select (a := 0) (b := b+b+1) (combine (hs i) (hs j) (· && ·)) (constant v)

def residueCost (n w b : ℕ) :=
  n*(w*(b+0+1)+adder w) + w*(b+b+1+0+1) + adder w + scaleCost w + adder w

variable (g : GSWGadget.Parameters q) (p : ℕ)
local notation "M" => errorCount g n p
local notation "Raw" => BatchTranscript (ZMod q) n (errorCount g n p)

theorem residue (hq : q = 2^w) {F : X → Raw} (hf : BatchSize S w F 0)
    {s : X → Fin n → Bool} (hs : ∀ i, Builds S {fun x ↦ s x i} b) (j : Fin M) :
    Has S w (fun x ↦ (F x).2 j - StoredParity.center g p (F x).1 (s x) j)
      (residueCost n w b) := by
  have hv (i : Fin n) : Has S w (fun x ↦
      binaryEmbed (s x) i * (F x).1 i j) (w*(b+0+1)) := by
    simp only [binaryEmbed,ite_mul,one_mul,zero_mul]
    exact select (hs i) (hf.mask i j)
  have ha := Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.sum hq _ hv Finset.univ
  rw [Finset.card_univ,Fintype.card_fin] at ha
  have ht := term (shape g n p j) (GSWMixedStoredView.weight g n p j) hs (w := w)
  simp only [sub_eq_add_neg]
  exact (plus hq (hf.body j) (negate hq (plus hq ha ht))).budget
    (by unfold residueCost; omega)

def checkCost (n m w b : ℕ) :=
  let c := residueCost n w b + w
  m * (c+c+1+1)

theorem deterministic (hq : q = 2^w) (E : ℕ) {s : StoredView g n p → Fin n → Bool}
    (hs : ∀ i, Builds (stored g p n w) {fun x ↦ s x i} b) :
    Builds (stored g p n w)
      {fun x ↦ StoredParity.check g p E (readView g (maskingView g x)) (s x)}
      (checkCost n M w b) := by
  let F := fun x : StoredView g n p ↦ readView g (maskingView g x)
  have hf : BatchSize (stored g p n w) w F 0 := by
    constructor
    · intro i j
      apply Builds.wires
      rintro _ ⟨u,rfl⟩
      exact ⟨_,⟨(some i,j,u),rfl⟩,rfl⟩
    · intro j
      apply Builds.wires
      rintro _ ⟨u,rfl⟩
      exact ⟨_,⟨(none,j,u),rfl⟩,rfl⟩
  have h := every (fun j x ↦ (LatticeCrypto.centeredRepr
    ((F x).2 j - StoredParity.center g p (F x).1 (s x) j)).natAbs ≤ E)
    (fun j ↦ interval hq (residue g p hq hf hs j) E)
  rw [Fintype.card_fin] at h
  convert h using 1
  congr 1
  funext x
  unfold StoredParity.check
  exact decide_eq_decide.mpr Iff.rfl
  rfl

open FormalProof4FHE.LWE.GSWOneCircular.Span

def tally (m : ℕ) (o : Bool) (v : Fin (2^m) → Bool) : ℕ :=
  ∑ i, (o ^^ v i).toNat

theorem majority_eq (o : Bool) (v : Fin (2^m) → Bool) :
    majority m o v = decide (2^m / 2 + 1 ≤ tally m o v) := by
  have h : vote o * (∑ i, vote (v i)) = ((2^m : ℕ) : ℤ) - 2*(tally m o v : ℤ) := by
    have he (i : Fin (2^m)) : vote o * vote (v i) =
        1 - 2 * ((o ^^ v i).toNat : ℤ) := by
      cases o <;> cases v i <;> norm_num [vote]
    rw [Finset.mul_sum]
    simp only [he,Finset.sum_sub_distrib,← Finset.mul_sum,tally,Nat.cast_sum,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  unfold majority
  rw [h]
  apply decide_eq_decide.mpr
  omega

def voteCost (m b : ℕ) :=
  let w := m+1
  2^m * (w*(b+0+1+0+1) + adder w) + w

theorem vote_size (o : Bool) (v : X → Fin (2^m) → Bool)
    (hv : ∀ i, Builds S {fun x ↦ v x i} b) :
    Builds S {fun x ↦ majority m o (v x)} (voteCost m b) := by
  let Q := 2^(m+1)
  let _ : NeZero Q := ⟨by unfold Q; positivity⟩
  have ht (i : Fin (2^m)) : Has S (m+1)
      (fun x ↦ ((o ^^ v x i).toNat : ZMod Q)) ((m+1)*(b+0+1+0+1)) := by
    have he (x : X) : ((o ^^ v x i).toNat : ZMod Q) =
        if o ^^ v x i then 1 else 0 := by cases o ^^ v x i <;> simp
    simp only [he]
    exact select (a := 0) (b := b+0+1) (combine (hv i) (.constant _ o) (fun y z ↦ z ^^ y))
      (constant 1)
  have hs := Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.sum
    (show Q = 2^(m+1) by rfl) _ ht Finset.univ
  rw [Finset.card_univ,Fintype.card_fin] at hs
  have hl (x : X) : tally m o (v x) < Q := by
    refine lt_of_le_of_lt (b := ∑ _ : Fin (2^m), 1) (Finset.sum_le_sum fun i _ ↦ ?_) ?_
    · cases o ^^ v x i <;> decide
    · simp [Q,pow_succ]
  have he (x : X) : (∑ i, ((o ^^ v x i).toNat : ZMod Q)).val = tally m o (v x) := by
    rw [← Nat.cast_sum,ZMod.val_natCast]
    exact Nat.mod_eq_of_lt (hl x)
  simpa only [he,majority_eq,voteCost] using
    threshold (show Q = 2^(m+1) by rfl) hs (2^m/2+1)

theorem labelled_size (g : Seed F₂ m) (o : Bool) (v : X → Fin (2^m) → Bool)
    (hv : ∀ i, Builds S {fun x ↦ v x i} b) :
    Builds S {fun x ↦ majority m o (labelled m g (v x))} (voteCost m (b+1)) := by
  apply vote_size
  intro i
  exact combine (hv i) (.constant _ false) (fun c _ ↦ decide (code c = atIndex g i))

noncomputable def votePoly (j : ℕ) (B : Polynomial ℕ) :=
  let w := Query.poly j
  w * (w*(B+1+0+1+0+1) + w*(4*w+2)) + w

theorem vote_bound (j k : ℕ) (B : Polynomial ℕ) :
    voteCost (Query.depth j k) (B.eval k+1) ≤ (votePoly j B).eval k := by
  have h := Query.depth_upper j k
  have h₁ : 2^Query.depth j k ≤ (Query.poly j).eval k := by omega
  have h₂ := (Nat.lt_two_pow_self (n := Query.depth j k)).trans_le h₁
  simp only [votePoly,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_zero,
    Polynomial.eval_one,Polynomial.eval_ofNat,voteCost,adder]
  gcongr <;> omega

def Decodes (S : Signals X) (D : X → ProbComp (Fin n → Bool)) (b : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (p : I → ℝ) (f : I → X → Fin n → Bool),
    (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧
    (∀ i j, Builds S {fun x ↦ f i x j} b) ∧
    ∀ x (K : (Fin n → Bool) → Bool),
      Sketch.accept (K <$> D x) = ∑ i, p i * Sketch.accept (pure (K (f i x)))

theorem validator (hq : q = 2^w) (E : ℕ) {D : StoredView g n p → ProbComp (Fin n → Bool)}
    (h : Decodes (stored g p n w) D b) :
    Mixture (stored g p n w) (StoredParity.validate g p E D) (checkCost n M w b) := by
  obtain ⟨I,inst,μ,f,hp,h1,hf,he⟩ := h
  exact ⟨I,inst,μ,fun i x ↦ StoredParity.check g p E (readView g (maskingView g x)) (f i x),
    hp,h1,fun i ↦ deterministic g p hq E (hf i),fun x ↦ he x _⟩

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

noncomputable def checkPoly (B : Polynomial ℕ) :=
  let d := Tangent.Clique.Direct.Flip.Original.size
  let w := (Polynomial.X + 1)^2
  let u := w*(4*w+2)
  let v := w*(2*u)
  let c := d*(w*(B+0+1)+u) + w*(B+B+1+0+1) + u + v + u + w
  rowPolynomial * (c+c+1+1)

theorem check_eval (B : Polynomial ℕ) (k : ℕ) :
    (checkPoly B).eval k = checkCost (dimension k) (count k) (width k) (B.eval k) := by
  simp only [checkPoly,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_one,
    Polynomial.eval_ofNat,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_zero,
    Tangent.Clique.Direct.Flip.Original.size_eq,rowPolynomial_eval]
  rfl

variable (O : ∀ k, ViewObserver k)

def DecoderSize : Prop :=
  ∀ j, ∃ B : Polynomial ℕ, ∀ᶠ k in Filter.atTop,
    Decodes (stored (native k) (publicSamples k) (dimension k) (width k))
      (WeakCompiler.candidate O j k) (B.eval k)

theorem validated (hd : DecoderSize O) : ValidatorSize O := by
  intro j
  obtain ⟨B,hb⟩ := hd j
  refine ⟨checkPoly B,?_⟩
  filter_upwards [hb] with k hk
  rw [check_eval]
  exact validator (native k) (publicSamples k) (show modulus k = 2^width k by unfold modulus; rfl)
    (radiusAt k) hk

section Planted
open Tensor.Frame Tensor.Frame.Uniform Tensor.Frame.Systematic Tensor.Frame.Divisor
open Tensor.Frame.Target Tensor.Frame.Target.Planted

variable (P : Polynomial ℕ)
  (A : ∀ k, Target.Input (d k) (dimension k) (Tensor.widthPoly.eval k) →
    Proposal (dimension k) (Tensor.widthPoly.eval k))

set_option maxHeartbeats 600000 in
theorem circular {B : Polynomial ℕ} (hl : HardAt Gates.helpers) (hd : Small O B)
    (hs : ∀ᶠ k in Filter.atTop, 2 ≤ ((P.eval k : ℕ) : ℝ) *
      Pr[= true | experiment (check (A k) (Planted.budget.eval k))].toReal)
    (hc : PlanSize (rows := Gates.helpers) (planAt P A)) (hv : DecoderSize O) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (noise k) (O k))) :=
  Gates.circular O P A hl hd hs hc (validated O hv)

end Planted
end FormalProof4FHE.LWE.GSWOneCircular.IntervalCover.Circuit.Gates.Validation
