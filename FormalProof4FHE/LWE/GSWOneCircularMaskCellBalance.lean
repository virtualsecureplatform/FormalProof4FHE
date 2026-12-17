import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import FormalProof4FHE.LWE.GSWOneCircularMaskCellDensity

/-! # Secret bits on a matching weighted by the full observer response -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.MaskCell.Block.TableGame.Shared.Edges.Density.Balance
open Extrapolate Prediction Restriction GSWQuadraticPreimage GSWSelfKey GSWSampling
open Reorder.Block.Fixed Reorder.Block.Fixed.Circuit BoundedMoment Arithmetic

inductive Axis | left | right | parity

variable {d : ℕ}
local notation "Edge" => Triangle.Index d

def sign (u : Axis) (e : Edge) (s : Bits d) : ℝ :=
  let x := s (Half.pair e).1
  let y := s (Half.pair e).2
  if (match u with | .left => x | .right => y | .parity => x ^^ y) then -1 else 1

def toggleAt (j : Fin d) : Equiv.Perm (Bits d) where
  toFun s i := if i = j then !(s i) else s i
  invFun s i := if i = j then !(s i) else s i
  left_inv s := by funext i; by_cases h : i = j <;> simp [h]
  right_inv s := by funext i; by_cases h : i = j <;> simp [h]

def vertex (u : Axis) (e : Edge) :=
  match u with
  | .right => (Half.pair e).2
  | _ => (Half.pair e).1

theorem flip (u : Axis) (e : Edge) (s : Bits d) :
    sign u e (toggleAt (vertex u e) s) = -sign u e s := by
  obtain ⟨i,j,h,rfl⟩ := Triangle.covers e
  cases u <;> cases hi : s i <;> cases hj : s j <;>
    simp [sign,vertex,toggleAt,Half.pair_rank,hi,hj,h.ne']

theorem keep (u : Axis) {T : Graph d} (ht : Separate T) {e f : Edge}
    (he : e ∈ T) (hf : f ∈ T) (hne : f ≠ e) (s : Bits d) :
    sign u f (toggleAt (vertex u e) s) = sign u f s := by
  obtain ⟨a,_,c,h⟩ := ht f hf e he hne
  cases u <;> simp [sign,toggleAt,vertex,a,c,h]

def field (u : Axis) (w : Edge → ℝ) (T : Graph d) (s : Bits d) :=
  ∑ e ∈ T, w e * sign u e s

theorem mgf (u : Axis) (w : Edge → ℝ) (hw : ∀ e, w e = 1 ∨ w e = -1)
    (T : Graph d) (ht : Separate T) (r : ℝ) :
    expectation ($ᵗ Bits d) (fun s ↦ Real.exp (r * field u w T s)) =
      (Real.cosh r)^T.card := by
  induction T using Finset.induction_on with
  | empty => simp [field,expectation_const]
  | @insert e T he ih =>
    have hs : Separate T := fun i hi j hj ↦ ht i (Finset.mem_insert_of_mem hi)
      j (Finset.mem_insert_of_mem hj)
    let Y := fun s ↦ Real.exp (r * field u w (insert e T) s)
    let Z := fun s ↦ Real.exp (r * field u w T s)
    let σ := toggleAt (vertex u e)
    have heq : expectation ($ᵗ Bits d) (fun s ↦ Y (σ s)) = expectation ($ᵗ Bits d) Y := by
      rw [SquaredBias.expectation_uniform_eq_sum_div,SquaredBias.expectation_uniform_eq_sum_div,
        Equiv.sum_comp σ Y]
    have hot (s : Bits d) : Y s + Y (σ s) = (2 * Real.cosh r) * Z s := by
      have hfix : field u w T (σ s) = field u w T s := by
        refine Finset.sum_congr rfl fun f hf ↦ ?_
        have hne : f ≠ e := by rintro rfl; contradiction
        rw [show σ = _ from rfl,keep u ht (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hf) hne s]
      have ht' : field u w (insert e T) = fun x ↦ w e * sign u e x + field u w T x := by
        funext x
        exact Finset.sum_insert he
      have hz : sign u e s = 1 ∨ sign u e s = -1 := by cases u <;> simp only [sign] <;> split <;> simp
      simp only [Y,Z,ht',hfix,show sign u e (σ s) = -sign u e s from flip u e s,
        mul_add,Real.exp_add,Real.cosh_eq]
      rcases hw e with h|h <;> rcases hz with h'|h' <;> simp [h,h'] <;> ring
    have ha := congrArg (expectation ($ᵗ Bits d)) (funext hot)
    rw [expectation_add,heq,expectation_const_mul] at ha
    change expectation ($ᵗ Bits d) Y = _
    rw [Finset.card_insert_of_notMem he,pow_succ]
    have hz : expectation ($ᵗ Bits d) Z = _ := ih hs
    rw [hz] at ha
    linarith


variable {m q : ℕ} [NeZero q] (χ : ProbComp (ZMod q))
  (F : Bits d × BatchTranscript (ZMod q) d m → ℝ)
local notation "X" => Pair.instanceDraw d m χ
local notation "H" => expectation X F

noncomputable def bias (u : Axis) (e : Edge) :=
  expectation X fun x ↦ sign u e x.1 * F x

theorem lift (f : Bits d → ℝ) :
    expectation X (fun x ↦ f x.1) = expectation ($ᵗ Bits d) f := by
  have h {A B : Type} [Fintype A] [Fintype B] (P : ProbComp A)
      (K : A → ProbComp B) (g : B → ℝ) :
      expectation (P >>= K) g = expectation P (fun x ↦ expectation (K x) g) :=
    expectation_bind P K g
  simp only [Pair.instanceDraw,h,expectation_pure,expectation_const]

theorem align (u : Axis) (T : Graph d) :
    ∃ w : Edge → ℝ, (∀ e, w e = 1 ∨ w e = -1) ∧
      expectation X (fun x ↦ field u w T x.1 * F x) = ∑ e ∈ T, |bias χ F u e| := by
  let w := fun e ↦ if 0 ≤ bias χ F u e then (1:ℝ) else -1
  refine ⟨w,fun e ↦ by unfold w; split <;> simp,?_⟩
  have he (e : Edge) : |bias χ F u e| = w e * bias χ F u e := by
    unfold w
    split <;> rename_i h
    · rw [abs_of_nonneg h,one_mul]
    · rw [abs_of_neg (lt_of_not_ge h),neg_one_mul]
  simp_rw [he,bias,← expectation_const_mul]
  simp only [field,expectation,Finset.sum_mul,mul_assoc,Finset.mul_sum]
  rw [Finset.sum_comm]

theorem entropy (hf : ∀ x, 0 ≤ F x) (hb : ∀ x, F x ≤ 1)
    (T : Graph d) (ht : Separate T) (u : Axis) (r b : ℝ)
    (hh : Real.exp (-b) ≤ H) :
    r * (∑ e ∈ T, |bias χ F u e|) ≤ (b + T.card * (r^2/2)) * H := by
  obtain ⟨w,hw,he⟩ := align χ F u T
  let C := b + T.card * (r^2/2)
  have hp := Span.mono_E X (f := fun x ↦
      r * (field u w T x.1 * F x) + (1-C) * F x)
    (g := fun x ↦ Real.exp (-C) * Real.exp (r * field u w T x.1)) (by
      intro x
      rw [← Real.exp_add]
      have h₁ := mul_le_mul_of_nonneg_right
        (Real.add_one_le_exp (-C + r * field u w T x.1)) (hf x)
      have h₂ := mul_le_of_le_one_right (Real.exp_pos (-C + r * field u w T x.1)).le (hb x)
      linarith only [h₁,h₂])
  rw [expectation_add,expectation_const_mul,expectation_const_mul,expectation_const_mul,he,
    lift χ (fun s ↦ Real.exp (r * field u w T s)),mgf u w hw T ht] at hp
  have hq := pow_le_pow_left₀ (Real.cosh_pos r).le (Real.cosh_le_exp_half_sq r) T.card
  have hu := mul_le_mul_of_nonneg_left hq (Real.exp_pos (-C)).le
  rw [← Real.exp_nat_mul,← Real.exp_add,show -C + T.card * (r^2/2) = -b by unfold C; ring] at hu
  change _ ≤ C * H
  linarith only [hp,hu,hh]


noncomputable def loadAt (e : Edge) :=
  |bias χ F .left e| + |bias χ F .right e| + |bias χ F .parity e|

noncomputable def share (e : Edge) (u v : Bool) :=
  expectation X fun x ↦ if x.1 (Half.pair e).1 = u ∧ x.1 (Half.pair e).2 = v then F x else 0

theorem deviation (e : Edge) (u v : Bool) :
    |4 * share χ F e u v - H| ≤ loadAt χ F e := by
  let b : Bool → ℝ := fun t ↦ if t then -1 else 1
  have he : 4 * share χ F e u v - H =
      b u * bias χ F .left e + b v * bias χ F .right e + (b u * b v) * bias χ F .parity e := by
    unfold share bias
    simp only [← expectation_const_mul,← SquaredBias.expectation_sub,← expectation_add]
    apply congrArg (expectation _)
    funext x
    cases h : x.1 (Half.pair e).1 <;> cases j : x.1 (Half.pair e).2 <;>
      cases u <;> cases v <;> simp [sign,h,j,b] <;> ring
  have ha (t : Bool) : |b t| = 1 := by cases t <;> simp [b]
  rw [he]
  refine (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl |>.trans ?_)
  simp only [abs_mul,ha,one_mul,loadAt,le_refl]

theorem balanced (hf : ∀ x, 0 ≤ F x) (hb : ∀ x, F x ≤ 1)
    (T : Graph d) (ht : Separate T) (t : ℝ) (hp : 0 < t)
    (hm : t^5 ≤ 2*T.card) (hh : Real.exp (-t) ≤ H) :
    ∃ e ∈ T, ∀ u v, t^2 * |4 * share χ F e u v - H| ≤ 8 * H := by
  have hpos : 0 < H := (Real.exp_pos _).trans_le hh
  have h (u : Axis) := entropy χ F hf hb T ht u (1/t^2) t hh
  have hall := add_le_add (add_le_add (h .left) (h .right)) (h .parity)
  rw [← mul_add,← mul_add,← Finset.sum_add_distrib,← Finset.sum_add_distrib] at hall
  have hbound : t^2 * (∑ e ∈ T, loadAt χ F e) ≤ T.card * (8 * H) := by
    have hh' := mul_le_mul_of_nonneg_left hall (show 0 ≤ t^4 by positivity)
    have ht' : (t^4 * (1/t^2)) = t^2 := by field_simp
    rw [← mul_assoc,ht'] at hh'
    refine hh'.trans ?_
    field_simp
    linarith only [hm,Nat.cast_nonneg (α := ℝ) T.card]
  have hn : T.Nonempty := Finset.card_pos.mp (by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz,Nat.cast_zero,mul_zero] at hm
    exact (by positivity : 0 < t^5).not_ge hm)
  obtain ⟨e,he,hmin⟩ := Finset.exists_min_image T (loadAt χ F) hn
  refine ⟨e,he,fun u v ↦ ?_⟩
  refine (mul_le_mul_of_nonneg_left (deviation χ F e u v) (sq_nonneg t)).trans ?_
  have hv := Finset.sum_le_sum (s := T) hmin
  rw [Finset.sum_const,nsmul_eq_mul] at hv
  apply le_of_mul_le_mul_left _ (by exact_mod_cast Finset.card_pos.mpr hn : (0:ℝ) < T.card)
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left hv (sq_nonneg t)).trans hbound


section Compare
variable (a : ℕ) (G : Recycle.Vec q (d.choose 2) → Bits d × BatchTranscript (ZMod q) d m → ℝ)
local notation "Tri" => BatchTranscript (ZMod q) d (d.choose 2)
local notation "M" => mass χ a G

def valueAt (R : Graph d) (L : Tri) (x : Bits d × BatchTranscript (ZMod q) d m) :=
  G (signal a R x.1 + payload L x.1) x

noncomputable def loss (R : Graph d) (L : Tri) (e : Edge) (u v : Bool) :=
  share χ (valueAt a G R L) e u v -
    share χ (valueAt a G (R.erase e) (L + correction a e u v)) e u v

theorem loss_eq (R : Graph d) (L : Tri) (e : Edge) (he : e ∈ R) (u v : Bool) :
    loss χ a G R L e u v = M R L - M (R.erase e) (L + correction a e u v) := by
  unfold loss share mass
  rw [← SquaredBias.expectation_sub,← SquaredBias.expectation_sub]
  apply congrArg (expectation _)
  funext x
  unfold valueAt
  rw [corner a R L e he]
  split <;> simp

theorem all_corners (pos : ∀ v x, 0 ≤ G v x) (p : ℕ) (R : Graph d) (L : Tri)
    (ho : Optimal a χ G p R L) (e : Edge) (he : e ∈ R) (u v : Bool) :
    p * M R L ≤ (R.card + p : ℝ) * loss χ a G R L e u v := by
  have hn : 0 < (R.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨e,he⟩
  have child (u v : Bool) :
      (R.card + p : ℝ) * M (R.erase e) (L + correction a e u v) ≤ R.card * M R L := by
    have ht := ho (R.erase e) (L + correction a e u v)
    have hw : ((R.erase e).card : ℝ) + 1 = R.card := by
      exact_mod_cast Finset.card_erase_add_one he
    rw [hw,div_le_div_iff₀ (by positivity) (by positivity)] at ht
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (R.card:ℝ)^p)
    have hp : 0 ≤ M (R.erase e) (L + correction a e u v) := by
      unfold mass expectation
      exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (pos _ _)
    linarith only [mul_le_mul_of_nonneg_right (power p _ hn) hp,
      mul_le_mul_of_nonneg_left ht hn.le]
  rw [loss_eq χ a G R L e he]
  linarith only [child u v]

theorem one (pos : ∀ v x, 0 ≤ G v x) (upper : ∀ v x, G v x ≤ 1)
    (p : ℕ) (R : Graph d) (L : Tri) (ho : Optimal a χ G p R L)
    (T : Graph d) (ht : T ⊆ R) (hs : Separate T)
    (t : ℝ) (hp : 0 < t) (hm : t^5 ≤ 2*T.card) (hh : Real.exp (-t) ≤ M R L) :
    ∃ e ∈ T, ∀ u v,
      t^2 * |4 * share χ (valueAt a G R L) e u v - M R L| ≤ 8 * M R L ∧
      p * M R L ≤ (R.card + p : ℝ) * loss χ a G R L e u v := by
  obtain ⟨e,he,hb⟩ := balanced χ (valueAt a G R L) (fun _ ↦ pos _ _) (fun _ ↦ upper _ _)
    T hs t hp hm hh
  exact ⟨e,he,fun u v ↦ ⟨hb u v,all_corners χ a G pos p R L ho e (ht he) u v⟩⟩

end Compare

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters Shared.Suffix

variable (p : ℕ)

def SmallCorner (A : ∀ k, ViewObserver k) (δ : ℕ → ℝ) : Prop :=
  ∀ k (E : LayoutAt blockSize k)
    (t : Recycle.Coins ((blockSize k).choose 2) (count k)) (i : Fin (count k))
    (z : BatchTranscript (ZMod (modulus k)) (dimension k) (count k)) (y : ZMod (modulus k)),
    let G := fun v x ↦
      (response (narrow k) (cutoff k) (native k) (publicSamples k) E (A k) (slots k (Suffix.fits k).le)
        (0,v) t i z y x)^2
    ∀ R : Graph (blockSize k), Difficult k R → ∀ L : TableAt blockSize k,
      Optimal (cutoff k) (narrow k) G p R L →
      let V := mass (narrow k) (cutoff k) G R L
      δ k < V → ∀ e ∈ R,
        (∀ u v, (k+1 : ℝ)^2 *
          |4 * share (narrow k) (valueAt (cutoff k) G R L) e u v - V| ≤ 8 * V) →
        ∃ u v, (R.card + p : ℝ) * loss (narrow k) (cutoff k) G R L e u v < p * V

theorem length (k : ℕ) (T : Graph (blockSize k))
    (ht : blockSize k + Relative.skip k < 2*T.card + Reorder.Block.cubic k) :
    (k+1 : ℝ)^5 ≤ 2*T.card := by
  have hdim : blockSize k + 1 = 2 * (k+1)^5 := by
    unfold blockSize
    have := cubic_lt k
    rw [Nat.sub_add_cancel (by omega),← Flip.Original.size_eq]
    simp [Flip.Original.size]
  have hx : Reorder.Block.cubic k ≤ (k+1)^5 :=
    Nat.pow_le_pow_right (by omega) (by decide)
  exact_mod_cast (show (k+1)^5 ≤ 2*T.card by omega)

theorem threshold : negligible (fun k : ℕ ↦ ENNReal.ofReal (Real.exp (-(k+1 : ℝ)))) := by
  refine negligible_of_le ?_ DiscreteGaussianTail.half_pow_negligible
  intro k
  apply ENNReal.ofReal_le_ofReal
  have h : Real.exp (-1) ≤ 1/2 := by
    rw [Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp 1])
  refine le_trans ?_ (pow_le_pow_left₀ (Real.exp_pos _).le h k)
  rw [← Real.exp_nat_mul,Real.exp_le_exp]
  linarith

theorem cubic_balanced {P : Polynomial ℕ} (hl : Hard Reorder.Block.cubic)
    (δ : ℕ → ℝ) (hδ : negligible (fun k ↦ ENNReal.ofReal (δ k)))
    (A : ∀ k, ViewObserver k) (hd : Small A P) (hc : SmallCorner p A δ) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (A k))) := by
  refine cubic_matching P p hl (fun k ↦ max (δ k) (Real.exp (-(k+1 : ℝ)))) ?_ A hd ?_
  · refine negligible_of_le ?_ (negligible_add hδ threshold)
    intro k
    rw [ENNReal.ofReal_max,Pi.add_apply]
    exact max_le le_self_add le_add_self
  intro k E t i z y G R hr L ho V hh T ht hs hsize
  have hb : ∀ v x, G v x ≤ 1 := by
    intro v x
    have h₁ {α : Type} (U : ProbComp α) (B : α → ProbComp Bool) : score U B ≤ 1 := by
      simpa only [score, ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top
        (show Pr[= true | U >>= B] ≤ 1 from probOutput_le_one)
    have h₂ {α : Type} (U : ProbComp α) (B : α → ProbComp Bool) : 0 ≤ score U B :=
      ENNReal.toReal_nonneg
    unfold G response acceptance
    rw [sq_le_one_iff_abs_le_one,abs_le]
    have h₃ {α : Type} (U : ProbComp α) (B C : α → ProbComp Bool) :
        -1 ≤ score U B - score U C ∧ score U B - score U C ≤ 1 := by
      constructor <;> linarith [h₁ U B,h₁ U C,h₂ U B,h₂ U C]
    exact h₃ _ _ _
  obtain ⟨e,he,hb'⟩ := one (narrow k) (cutoff k) G (fun _ _ ↦ sq_nonneg _) hb p R L ho
    T ht hs (k+1 : ℝ) (by positivity) (length k T hsize) ((le_max_right _ _).trans hh.le)
  obtain ⟨u,v,hlt⟩ := hc k E t i z y R hr L ho (lt_of_le_of_lt (le_max_left _ _) hh)
    e (ht he) (fun u v ↦ (hb' u v).1)
  exact False.elim (hlt.not_ge (hb' u v).2)

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.MaskCell.Block.TableGame.Shared.Edges.Density.Balance
