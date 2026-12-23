import FormalProof4FHE.LWE.GSWOneCircularHintGramRow
import FormalProof4FHE.LWE.GSWOneCircularReorderEncoding

/-! # Fixing a row transformation before the masks are drawn -/

open OracleComp
open scoped FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Hint.Gram.Moment.Divisor.Row.Fixed
open Tangent.Clique.Direct.Reorder.Block.Fixed
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit

variable {d n r q L b : ℕ} [NeZero d] (u v : Fin n) (w E T : ℕ)
  (hu : u ≠ v) (G : Masks d n r → Coeff r)

def once (t : Tag n d) (M : Masks d n r) := propose u v hu G M t

def good (t : Tag n d) (M : Masks d n r) := hit M (once u v hu G t M) u v w E T

theorem fixing :
    ∃ t : Tag n d, Pr[fun M ↦ possible M (G M) w E T | $ᵗ Masks d n r] ≤
      ((n*d)^2 : ℕ) * Pr[good u v w E T hu G t | $ᵗ Masks d n r] := by
  let P := good u v w E T hu G
  let B := fun t : Tag n d ↦ fun M ↦ P t (action u v hu r t M)
  have he (t : Tag n d) : Pr[B t | $ᵗ Masks d n r] = Pr[P t | $ᵗ Masks d n r] := by
    let e := action u v hu r t
    have hh := evalDist_map_bijective_uniform_cross (α := Masks d n r) (β := Masks d n r)
      e e.bijective
    rw [← probEvent_congr' (p := P t) (q := P t) (fun _ _ ↦ Iff.rfl) hh,probEvent_map]
  have hn : (Finset.univ : Finset (Tag n d)).Nonempty :=
    ⟨(u,v,0,0),Finset.mem_univ _⟩
  obtain ⟨t,_,ht⟩ := Finset.exists_max_image Finset.univ
    (fun a ↦ Pr[P a | $ᵗ Masks d n r]) hn
  refine ⟨t,le_trans (b := ∑ a, Pr[B a | $ᵗ Masks d n r]) ?_ ?_⟩
  · refine le_trans ?_ (probEvent_exists_finset_le_sum Finset.univ ($ᵗ Masks d n r) B)
    apply probEvent_mono''
    intro M hm
    obtain ⟨a,ha⟩ := witness M (G M) u v w E T hu hm
    refine ⟨a,Finset.mem_univ _,?_⟩
    simpa only [B,P,good,once,propose,Equiv.symm_apply_apply] using ha
  · simp only [he]
    refine (Finset.sum_le_sum ht).trans ?_
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Tag,
      Fintype.card_prod,Fintype.card_fin,show n*(n*(d*d)) = (n*d)^2 by ring,P,le_refl]

section Boolean

variable {X I : Type} {S : Signals X} {m : ℕ}

theorem disjoin (f : I → X → Prop) [∀ i x, Decidable (f i x)]
    (hf : ∀ i, Builds S {fun x ↦ decide (f i x)} m) (t : Finset I) :
    Builds S {fun x ↦ decide (∃ i ∈ t, f i x)} (t.card * (m+1)) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, false_and, exists_false, decide_false,
      Finset.card_empty,zero_mul]
    exact .constant _ _
  | @insert i t hi ih =>
    have he : (fun x ↦ decide (∃ j ∈ insert i t, f j x)) =
        fun x ↦ decide (f i x) || decide (∃ j ∈ t, f j x) := by
      funext x
      simp
    rw [he,Finset.card_insert_of_notMem hi]
    exact (Circuit.combine (hf i) ih (· || ·)).budget (by rw [Nat.succ_mul]; omega)

theorem conjunction (f : I → X → Prop) [∀ i x, Decidable (f i x)]
    (hf : ∀ i, Builds S {fun x ↦ decide (f i x)} m) (t : Finset I) :
    Builds S {fun x ↦ decide (∀ i ∈ t, f i x)} (t.card * (m+1)) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty,false_implies,implies_true,decide_true,
      Finset.card_empty,zero_mul]
    exact .constant _ _
  | @insert i t hi ih =>
    have he : (fun x ↦ decide (∀ j ∈ insert i t, f j x)) =
        fun x ↦ decide (f i x) && decide (∀ j ∈ t, f j x) := by
      funext x
      simp
    rw [he,Finset.card_insert_of_notMem hi]
    exact (Circuit.combine (hf i) ih (· && ·)).budget (by rw [Nat.succ_mul]; omega)


def readable (S : Signals X) (b : ℕ) (f : X → ZMod d) :=
  ∀ i : Fin b, (fun x ↦ (word b (f x)).getLsbD i.val) ∈ S

theorem equality (hd : d = 2^b) (f : X → ZMod d) (hf : readable S b f) (z : ZMod d) :
    Builds S {fun x ↦ decide (f x = z)} (b*2) := by
  let F (i : Fin b) (x : X) := (word b (f x)).getLsbD i.val = (word b z).getLsbD i.val
  have hb (i : Fin b) : Builds S {fun x ↦ decide (F i x)} 1 :=
    Circuit.combine (single (hf i)) (.constant S ((word b z).getLsbD i.val))
      (fun a b ↦ decide (a = b))
  have he (x : X) : (∀ i ∈ Finset.univ, F i x) ↔ f x = z := by
    refine ⟨fun h ↦ ?_,fun h i _ ↦ by simp [F,h]⟩
    have ht : word b (f x) = word b z :=
      BitVec.eq_of_getLsbD_eq fun i hi ↦ h ⟨i,hi⟩ (Finset.mem_univ _)
    have hv := congrArg BitVec.toNat ht
    apply ZMod.val_injective
    simpa only [word,BitVec.toNat_ofNat,← hd,Nat.mod_eq_of_lt (f x).val_lt,
      Nat.mod_eq_of_lt z.val_lt] using hv
  simpa only [he,Finset.card_univ,Fintype.card_fin] using conjunction F hb Finset.univ

def tableSize (b d : ℕ) := d*d*(b*2 + b*2 + 1 + 1 + 1)

theorem lookup (hd : d = 2^b) (f g : X → ZMod d) (hf : readable S b f)
    (hg : readable S b g) (op : ZMod d → ZMod d → Bool) :
    Builds S {fun x ↦ op (f x) (g x)} (tableSize b d) := by
  let F (p : ZMod d × ZMod d) (x : X) := (f x = p.1 ∧ g x = p.2) ∧ op p.1 p.2 = true
  have hb (p : ZMod d × ZMod d) :
      Builds S {fun x ↦ decide (F p x)} (b*2 + b*2 + 1 + 1) := by
    have h := Circuit.combine (Circuit.combine (equality hd f hf p.1)
      (equality hd g hg p.2) (· && ·)) (.constant S (op p.1 p.2)) (· && ·)
    simpa [F] using h
  have he (x : X) : (∃ i ∈ Finset.univ, F i x) ↔ op (f x) (g x) = true := by
    constructor
    · rintro ⟨⟨a,b⟩,_,⟨ha,hb⟩,h⟩
      exact (congrArg₂ op ha hb).trans h
    exact fun h ↦ ⟨(f x,g x),Finset.mem_univ _,⟨rfl,rfl⟩,h⟩
  have hdtrue (a : Bool) : decide (a = true) = a := by cases a <;> rfl
  simpa only [he,Finset.card_univ,Fintype.card_prod,ZMod.card,tableSize,hdtrue] using
    disjoin F hb Finset.univ

end Boolean

abbrev Place (n r b : ℕ) := Fin n × Fin r × Fin b

def maskBit (i : Place n r b) (M : Masks d n r) :=
  (word b (M i.1 i.2.1)).getLsbD i.2.2.val

def wires (d n r b : ℕ) : Signals (Masks d n r) := Set.range (maskBit (b := b))

variable {m : ℕ} (j : Fin r → Fin m)

def extract (d : ℕ) (x : BatchTranscript (ZMod q) n m) : Masks d n r :=
  Matrix.of fun i a ↦ ((x.1 i (j a)).val : ZMod d)

omit [NeZero d] in
theorem low (hd : d = 2^b) (hl : b ≤ L) (i : Fin n) (a : Fin r) :
    readable (batch q n m L) b (fun x ↦ extract j d x i a) := by
  intro t
  refine ⟨(some i,j a,⟨t.val,t.isLt.trans_le hl⟩),?_⟩
  funext x
  simp only [bit,extract,Matrix.of_apply,word,BitVec.getLsbD_ofNat,ZMod.val_natCast,
    hd,Nat.testBit_mod_two_pow,decide_eq_true t.isLt,decide_eq_true (t.isLt.trans_le hl),
    Bool.true_and]

def prepareMasks (t : Tag n d) (x : BatchTranscript (ZMod q) n m) : Masks d n r :=
  (action u v hu r t).symm (extract j d x)

theorem coordinate (hd : d = 2^b) (hl : b ≤ L) (t : Tag n d) (i : Place n r b) :
    Builds (batch q n m L) {fun x ↦ maskBit i (prepareMasks u v hu j t x)}
      (tableSize b d) := by
  let a := (Pair.move u v t.1 t.2.1).symm i.1
  let op (z y : ZMod d) :=
    (word b (factor v (unitAt t.2.2.1)⁻¹ a *
      (z + if a = v then -(t.2.2.2.val : ZMod d) * y else 0))).getLsbD i.2.2.val
  exact lookup hd _ _ (low (q := q) j hd hl a i.2.1) (low j hd hl u i.2.1) op

def gates (r b d : ℕ) := (r*b) * tableSize b d

theorem preprocess (hd : d = 2^b) (hl : b ≤ L) (t : Tag n d) :
    Builds (batch q n m L)
      (pull (prepareMasks u v hu j t) (wires d n r b)) (gates r b d) := by
  let σ := Pair.move u v t.1 t.2.1
  let f := prepareMasks (q := q) u v hu j t
  let row (p : Fin r × Fin b) := fun x ↦ maskBit (σ v,p) (f x)
  have hr : Builds (batch q n m L) (Set.range row) (gates r b d) := by
    simpa only [Fintype.card_prod,Fintype.card_fin,gates] using
      bank row (m := tableSize b d) (fun p ↦ coordinate u v hu j hd hl t (σ v,p))
  have full := Builds.parallel (Builds.wires (Set.Subset.rfl (s := batch q n m L))) hr
  rw [zero_add] at full
  have hw : pull f (wires d n r b) ⊆ batch q n m L ∪ Set.range row := by
    rintro _ ⟨_,⟨⟨i,p⟩,rfl⟩,rfl⟩
    by_cases hi : i = σ v
    · subst i
      exact Or.inr ⟨p,rfl⟩
    left
    let a := σ.symm i
    have ha : a ≠ v := fun h ↦ hi ((σ.apply_symm_apply i).symm.trans (congrArg σ h))
    have he (x : BatchTranscript (ZMod q) n m) :
        f x i p.1 = extract j d x a p.1 := by
      change factor v (unitAt t.2.2.1)⁻¹ a *
        (extract j d x a p.1 + if a = v then
          -(t.2.2.2.val : ZMod d) * extract j d x u p.1 else 0) = _
      simp [factor,ha]
    change (fun x ↦ (word b (f x i p.1)).getLsbD p.2.val) ∈ _
    simp only [he]
    exact low j hd hl a p.1 p.2
  simpa using Builds.series full (.wires hw)

theorem compose (hd : d = 2^b) (hl : b ≤ L) (t : Tag n d)
    {out : Signals (Coeff r)} {N : ℕ} (h : Builds (wires d n r b) (pull G out) N) :
    Builds (batch q n m L)
      (pull (fun x ↦ once u v hu G t (extract j d x)) out) (gates r b d + N) := by
  have hs := h.subst (prepareMasks (q := q) u v hu j t)
  rw [pull,pull,pull,Set.image_image] at hs
  exact .series (preprocess u v hu j hd hl t) hs

open IntervalCover GSWSampling GSWStoredSecurityView Prediction Reduction WeakCompiler BoundedMoment
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

noncomputable def gatePoly : Polynomial ℕ :=
  let l := (Polynomial.X + 1)^2
  Tensor.widthPoly * l * (auxPoly * auxPoly * (l*2 + l*2 + 1 + 1 + 1))

theorem gate_bound {k : ℕ} (hk : exponent k ≤ scale k ^ 2) :
    gates (samples k) (exponent k) (small k) ≤ gatePoly.eval k := by
  simp only [gatePoly,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_pow,
    Polynomial.eval_X,Polynomial.eval_ofNat,Polynomial.eval_one,Tensor.width_eval]
  unfold gates tableSize
  refine Nat.mul_le_mul (Nat.mul_le_mul (width_le hk) hk)
    (Nat.mul_le_mul (Nat.mul_le_mul (polynomial k) (polynomial k)) ?_)
  unfold scale at hk
  omega

attribute [local irreducible] small samples target allowance exponent

abbrev Advice (k : ℕ) := Tag (dimension k) (small k)
variable (F : ∀ k, Propose k) (a : ∀ k, Advice k)

set_option maxHeartbeats 700000 in
def algorithm (k : ℕ) : Propose k :=
  once (first k) (second k) (distinct k) (F k) (a k)

theorem efficient (P : Polynomial ℕ)
    (out : ∀ k, Signals (Coeff (samples k)))
    (hf : ∀ k, Builds (wires (small k) (dimension k) (samples k) (exponent k))
      (pull (F k) (out k)) (P.eval k)) :
    ∀ᶠ k in Filter.atTop, ∀ (m : ℕ) (j : Fin (samples k) → Fin m),
      Builds (batch (modulus k) (dimension k) m (scale k ^ 2))
        (pull (fun x ↦ algorithm F a k (extract j (small k) x)) (out k))
        ((gatePoly + P).eval k) := by
  filter_upwards [eventually_fits] with k hk
  intro m j
  have hd : small k = 2 ^ exponent k := by unfold small; rfl
  rw [Polynomial.eval_add]
  exact (compose (q := modulus k) (first k) (second k) (distinct k) (F k) j hd hk
    (a k) (hf k)).budget (Nat.add_le_add_right (gate_bound hk) _)

theorem advice (P : Polynomial ℕ) :
    ∃ z : ∀ k, Advice k, ∀ k,
      ((P.eval k:ℕ):ℝ) * Pr[works F k | $ᵗ Input k].toReal ≤
        (((Row.loss P).eval k:ℕ):ℝ) * Pr[solves (algorithm F z) k | $ᵗ Input k].toReal := by
  choose z hz using fun k ↦ fixing (first k) (second k) (target k) (narrowPrecision k)
    (allowance k) (distinct k) (F k)
  refine ⟨z,fun k ↦ ?_⟩
  have hm := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
    probEvent_ne_top) (hz k)
  rw [ENNReal.toReal_mul,ENNReal.toReal_natCast] at hm
  refine (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α := ℝ) (P.eval k))).trans ?_
  have he : (Row.loss P).eval k = P.eval k * (dimension k * auxPoly.eval k)^2 := by
    simp only [Row.loss,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_pow,
      Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one,Tensor.dim_eq,scale]
  rw [he,Nat.cast_mul (P.eval k) ((dimension k * auxPoly.eval k)^2),← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ ENNReal.toReal_nonneg
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Nat.cast_le.mpr (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (polynomial k)) 2)

theorem circular (P : Polynomial ℕ) (D : ∀ k, ViewObserver k)
    (hp : ∀ᶠ k in Filter.atTop,
      1 ≤ ((P.eval k:ℕ):ℝ) * Pr[works F k | $ᵗ Input k].toReal)
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroGap D k)))
    (hc : ∀ (z : ∀ k, Advice k) j, negligible (fun k ↦ ENNReal.ofReal (binaryGap
      (IntervalCover.plan (r := fun x ↦ trials (Row.loss P) x * samples x)
        (solver (r := samples) (build (algorithm F z)) (Row.loss P)))
        (WeakCompiler.candidate D j) k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (noise k) (D k))) := by
  obtain ⟨z,hr⟩ := advice F P
  refine Divisor.circular (algorithm F z) (Row.loss P) D ?_ hz (hc z)
  filter_upwards [hp] with k hk
  exact hk.trans (hr k)

end FormalProof4FHE.LWE.GSWOneCircular.Hint.Gram.Moment.Divisor.Row.Fixed
