import FormalProof4FHE.LWE.GSWOneCircularMaskCellInterior

/-! # One-edge comparisons on arbitrary residual graphs -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.MaskCell.Block.TableGame.Shared.Edges
open Extrapolate Prediction Restriction GSWQuadraticPreimage GSWSelfKey GSWSampling
open Reorder.Block.Fixed Reorder.Block.Fixed.Circuit BoundedMoment Arithmetic Shared.Compose Shared.Suffix

section Finite
variable {q d m l : ℕ} [NeZero q] (χ : ProbComp (ZMod q))
local notation "Raw" j:arg => BatchTranscript (ZMod q) d j
local notation "Base" => Raw m
local notation "One" => Raw 1
local notation "Full" => Raw (m+2)


abbrev Graph (d : ℕ) := Finset (Triangle.Index d)

def Free (R : Graph d) (S : Finset (Fin d)) :=
  ∀ c ∈ R, (Half.pair c).1 ∉ S ∨ (Half.pair c).2 ∉ S

def signal (a : ℕ) (R : Graph d) (s : Bits d) : Recycle.Vec q (d.choose 2) :=
  fun c ↦ if c ∈ R then Triangle.signal a s c else 0

def restrict (R : Graph d) (L : Raw (d.choose 2)) : Raw (d.choose 2) :=
  (fun i c ↦ if c ∈ R then L.1 i c else 0,fun c ↦ if c ∈ R then L.2 c else 0)

omit [NeZero q] in
theorem restricted (R : Graph d) (L : Raw (d.choose 2)) (s : Bits d) (c : Triangle.Index d) :
    payload (restrict R L) s c = if c ∈ R then payload L s c else 0 := by
  by_cases h : c ∈ R <;> simp [payload,restrict,vecMul,dotProduct,h]

open Arithmetic GSWStoredSecurityView
variable {n w b : ℕ} (a : ℕ) (g : GSWGadget.Parameters q) (p : ℕ)
  (E : Fin d ⊕ Fin (n-d) ≃ Fin n) (D : Observer g n p)
local notation "N" => d.choose 2
local notation "M" => errorCount g n p
local notation "Tri" => Raw (d.choose 2)
local notation "Out" => BatchTranscript (ZMod q) n M

variable (j : Fin (d.choose 2) → Fin m)
  (L : BatchTranscript (ZMod q) d (d.choose 2))
  (t : Recycle.Coins (d.choose 2) (errorCount g n p)) (i : Fin (errorCount g n p))
  (z : BatchTranscript (ZMod q) n (errorCount g n p)) (y : ZMod q)
variable (S : Finset (Fin d))

variable (R : Graph d)

def offset (s : Bits d) := restrict R (Interior.fixedPart a S s) + L

omit [NeZero q] in
theorem equation (hf : Free R S) (s : Bits d) :
    payload (offset a L S R s) s = signal a R s + payload L s := by
  have he : payload (restrict R (Interior.fixedPart (q := q) a S s)) s = signal a R s := by
    funext c
    rw [restricted,Interior.exact]
    by_cases h : c ∈ R
    · rcases hf c h with ht|ht <;> simp [signal,h,part,Interior.outside,ht]
    simp [signal,h]
  rw [← he]
  simp only [payload,offset,Prod.fst_add,Prod.snd_add,vecMul_add]
  abel

theorem translated (hf : Free R S) (hj : Function.Injective j) :
    expectation (Pair.instanceDraw d m χ)
      (fun x ↦ (response χ a g p E D j (0,signal a R x.1 + payload L x.1) t i z y x)^2) =
    expectation (Pair.instanceDraw d m χ)
      (fun x ↦ (response χ a g p E D j (offset a L S R x.1) t i z y x)^2) := by
  classical
  simp_rw [← equation a L S R hf]
  let V : Bits d → Masks q d m := fun s r ↦ Function.extend j ((offset a L S R s).1 r) (fun _ ↦ 0)
  have hv (s r u) : V s r (j u) = (offset a L S R s).1 r u := hj.extend_apply _ _ _
  have he (x : Bits d × Base) : Arithmetic.select j (0,payload (offset a L S R x.1) x.1) (Interior.slide V x).2 =
      Arithmetic.select j (offset a L S R x.1) x.2 := by
    apply Prod.ext
    · ext r u
      simp [Arithmetic.select,Interior.slide,move,hv]
    funext u
    have hm : vecMul (binaryEmbed x.1) (V x.1) (j u) =
        vecMul (binaryEmbed x.1) (offset a L S R x.1).1 u := by simp [vecMul,dotProduct,hv]
    simp only [Arithmetic.select,Interior.slide,move,payload,Pi.add_apply,Pi.sub_apply,hm]
    abel
  conv_lhs => rw [← expectation_congr_evalDist (Interior.slide_law χ V),expectation_map]
  apply congrArg (expectation _)
  funext x
  have hk (v : Out) : read a g p E D j (0,payload (offset a L S R x.1) x.1) t i v (Interior.slide V x).2 =
      read a g p E D j (offset a L S R x.1) t i v x.2 := by
    funext u
    simp only [read,he]
  simp only [response,acceptance,show (Interior.slide V x).1 = x.1 from rfl,hk]

noncomputable def mass (F : Recycle.Vec q (d.choose 2) → Bits d × BatchTranscript (ZMod q) d m → ℝ)
    (R : Graph d) (L : Tri) :=
  expectation (Pair.instanceDraw d m χ) (fun x ↦ F (signal a R x.1 + payload L x.1) x)

theorem residual (hf : Free R S) (hl : l ≤ S.card) (hj : Function.Injective j)
    (hq : q = 2^w) (hd : Mixture (stored g p n w) D b)
    (β : ℝ) (hh : ∀ f : BatchTranscript (ZMod q) l (m+2) → Bool,
      Builds (batch q l (m+2) w) {f} ((d+1)*(m+2)*w*w+
        (2*(countGates n d M w (adder w) 0+b)+1)) →
      LearningWithErrors.realAdvantage (binary l (m+2) χ) (fun x ↦ pure (f x)) ≤ β) :
    mass χ a (fun v x ↦ (response χ a g p E D j (0,v) t i z y x)^2) R L ≤ 4*β := by
  let K := fun (v : Out) (s : Bits d) ↦ Shared.read a g p E D j (offset a L S R s) t i v
  have hp (v : Out) : Public (Interaction.layout hl) (K v) := by
    intro u r
    simp only [K,offset,Interior.fixedPart,Interaction.independent hl u r]
  have hb (v v' : Out) : |cross χ (Interaction.layout hl) (K v) (K v')| ≤ β :=
    bound χ _ hq _ _ (fun s ↦ pair_size a g p E D j (offset a L S R s) t i v hq v' hd) β hh
  unfold mass
  rw [translated χ a g p E D j L t i z y S R hf hj]
  exact moment χ (Interaction.layout hl) (K z) (K (z + (0,unitAt i y))) (hp _) (hp _)
    (fun s ↦ null a g p E D j (offset a L S R s) t i z y) β (hb _ _) (hb _ _) (hb _ _)

end Finite

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
variable {r l : ℕ → ℕ} (P : Polynomial ℕ)

theorem late (hr : ∀ k, r k ≤ dimension k) (hl : Hard l) :
    ∃ ε : ℕ → ℝ, negligible (fun k ↦ ENNReal.ofReal (ε k)) ∧
      ∀ k (D : ViewObserver k), Within P k D → ∀ (E : LayoutAt r k)
        (t : Recycle.Coins ((r k).choose 2) (count k)) (i : Fin (count k))
        (z : BatchTranscript (ZMod (modulus k)) (dimension k) (count k)) (y : ZMod (modulus k)),
        let G := fun v x ↦
          (response (narrow k) (cutoff k) (native k) (publicSamples k) E D (slots k (hr k))
            (0,v) t i z y x)^2
        ∀ R : Graph (r k), ∀ S : Finset (Fin (r k)), Free R S → l k ≤ S.card → ∀ L : TableAt r k,
          mass (narrow k) (cutoff k) G R L ≤ ε k := by
  let Q := Reorder.Block.Fixed.Circuit.budget (Shared.size P)
  choose f hf hmax using maximum l Q
  let b := fun k ↦ Reorder.Block.Fixed.Circuit.cost l k (f k)
  refine ⟨fun k ↦ 4*b k,?_,?_⟩
  · refine negligible_of_le ?_ (negligible_polynomial_mul (hl Q f hf) 4)
    intro k
    rw [Polynomial.eval_ofNat,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      Nat.cast_ofNat]
  intro k D hd E t i z y G R S hR hs L
  have hj : Function.Injective (slots k (hr k)) :=
    fun _ _ ha ↦ Fin.ext (congrArg (Fin.val (n := auxCount k)) ha)
  apply residual (narrow k) (cutoff k) (native k) (publicSamples k) E D _ L t i z y S R hR hs hj
    (show modulus k = 2^width k by unfold modulus width; rfl) hd
  rw [aux_eq]
  intro v hv
  apply hmax k v
  apply hv.budget
  refine le_trans (Nat.add_le_add_left ?_ _) (padding (Shared.size P) k (hr k))
  rw [Shared.size,Polynomial.eval_add,Polynomial.eval_one,Polynomial.eval_mul,
    Polynomial.eval_ofNat,Polynomial.eval_add]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_right
    (polynomial k (hr k)) _)) _



section Delete

variable {q d m : ℕ} [NeZero q] (a : ℕ) (χ : ProbComp (ZMod q))
  (F : Recycle.Vec q (d.choose 2) → Bits d × BatchTranscript (ZMod q) d m → ℝ)
local notation "Tri" => BatchTranscript (ZMod q) d (d.choose 2)
local notation "H" => mass χ a F

def correction (e : Triangle.Index d) (u v : Bool) : Tri :=
  let w : ZMod q := 2^a
  (fun i c ↦ if c = e then
    (if i = (Half.pair e).1 ∧ !v then w else 0) +
    (if i = (Half.pair e).2 ∧ !u then w else 0) else 0,
    fun c ↦ if c = e ∧ !u ∧ !v then w else 0)

def signedUnit (e : Triangle.Index d) (s : Bits d) : Recycle.Vec q (d.choose 2) :=
  fun c ↦ if c = e then
    if s (Half.pair e).1 = s (Half.pair e).2 then 2^a else -(2^a) else 0

omit [NeZero q] in
theorem corner (R : Graph d) (L : Tri) (e : Triangle.Index d) (he : e ∈ R)
    (s : Bits d) (u v : Bool) :
    signal a (R.erase e) s + payload (L + correction a e u v) s =
      signal a R s + payload L s +
        (if s (Half.pair e).1 = u ∧ s (Half.pair e).2 = v then signedUnit a e s else 0) := by
  have ha : payload (L + correction a e u v) s =
      payload L s + payload (correction a e u v) s := by
    simp only [payload,Prod.fst_add,Prod.snd_add,vecMul_add]
    abel
  rw [ha]
  funext c
  by_cases hc : c = e
  · subst c
    obtain ⟨i,j,h,rfl⟩ := Triangle.covers e
    cases hi : s i <;> cases hj : s j <;> cases u <;> cases v <;>
      simp [signal,he,Triangle.signal_rank,signedUnit,Half.pair_rank,hi,hj,
        payload,correction,vecMul,dotProduct,binaryEmbed,mul_add,Finset.sum_add_distrib,mul_ite] <;>
      ring
  split <;> simp [signal,hc,payload,correction,vecMul,dotProduct,signedUnit]

noncomputable def moved (R : Graph d) (L : Tri) (e : Triangle.Index d) :=
  expectation (Pair.instanceDraw d m χ) (fun x ↦
    F (signal a R x.1 + payload L x.1 + signedUnit a e x.1) x)

theorem four (R : Graph d) (L : Tri) (e : Triangle.Index d) (he : e ∈ R) :
    H (R.erase e) (L + correction a e false false) +
    H (R.erase e) (L + correction a e false true) +
    H (R.erase e) (L + correction a e true false) +
    H (R.erase e) (L + correction a e true true) =
      3 * H R L + moved a χ F R L e := by
  unfold mass moved
  rw [← expectation_add,← expectation_add,← expectation_add,← expectation_const_mul,← expectation_add]
  apply congrArg (expectation _)
  funext x
  simp only [corner a R L e he]
  cases x.1 (Half.pair e).1 <;> cases x.1 (Half.pair e).2 <;> simp <;> ring



variable (p : ℕ)

def Optimal (R : Graph d) (L : Tri) : Prop :=
  ∀ T : Graph d, ∀ K : Tri,
    H T K / (T.card + 1 : ℝ)^p ≤ H R L / (R.card + 1 : ℝ)^p

theorem maximum_exists : ∃ (R : Graph d) (L : Tri), Optimal a χ F p R L := by
  classical
  obtain ⟨⟨R,L⟩,_,hw⟩ := Finset.exists_max_image (Finset.univ : Finset (Graph d × Tri))
    (fun x ↦ H x.1 x.2 / (x.1.card + 1 : ℝ)^p) Finset.univ_nonempty
  exact ⟨R,L,fun T K ↦ hw (T,K) (Finset.mem_univ _)⟩

theorem power (x : ℝ) (hx : 0 < x) :
    (x + p) * x^p ≤ x * (x+1)^p := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Nat.cast_succ,pow_succ,pow_succ]
    have hv := mul_le_mul_of_nonneg_right ih (by positivity : 0 ≤ x+1)
    linarith only [hv,show 0 ≤ (p:ℝ)*x^p by positivity]

theorem penalty (pos : ∀ v x, 0 ≤ F v x) (R : Graph d) (L : Tri)
    (ho : Optimal a χ F p R L) (e : Triangle.Index d) (he : e ∈ R) :
    3 * p * H R L ≤ R.card * (H R L - moved a χ F R L e) := by
  have hn : 0 < (R.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨e,he⟩
  have child (u v : Bool) :
      (R.card + p : ℝ) * H (R.erase e) (L + correction a e u v) ≤ R.card * H R L := by
    have ht := ho (R.erase e) (L + correction a e u v)
    have hw : ((R.erase e).card : ℝ) + 1 = R.card := by
      exact_mod_cast Finset.card_erase_add_one he
    rw [hw,div_le_div_iff₀ (by positivity) (by positivity)] at ht
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (R.card:ℝ)^p)
    have hp : 0 ≤ H (R.erase e) (L + correction a e u v) := by
      unfold mass expectation
      exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (pos _ _)
    linarith only [mul_le_mul_of_nonneg_right (power p _ hn) hp,
      mul_le_mul_of_nonneg_left ht hn.le]
  have ht := add_le_add (add_le_add (add_le_add (child false false) (child false true))
    (child true false)) (child true true)
  rw [← mul_add,← mul_add,← mul_add,four a χ F R L e he] at ht
  have hm : 0 ≤ moved a χ F R L e := by
    unfold moved expectation
    exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (pos _ _)
  linarith only [ht,mul_nonneg (Nat.cast_nonneg (α := ℝ) p) hm]

theorem total (pos : ∀ v x, 0 ≤ F v x) (R : Graph d) (L : Tri)
    (ho : Optimal a χ F p R L) (hr : R.Nonempty) :
    3 * p * H R L ≤ ∑ e ∈ R, (H R L - moved a χ F R L e) := by
  have hs := Finset.sum_le_sum (s := R) (fun e he ↦ penalty a χ F p pos R L ho e he)
  rw [Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum] at hs
  exact le_of_mul_le_mul_left hs (by exact_mod_cast Finset.card_pos.mpr hr)

/-- Only a signed sum at a maximizing graph must be controlled. -/
def Condition (l : ℕ) (δ : ℝ) : Prop :=
  ∀ R : Graph d, ∀ L : Tri, Optimal a χ F p R L → δ < H R L →
    (∀ S : Finset (Fin d), l ≤ S.card → ¬ Free R S) →
      ∑ e ∈ R, (H R L - moved a χ F R L e) < 3 * p * H R L

theorem full (pos : ∀ v x, 0 ≤ F v x) (l : ℕ) (hl : l ≤ d) (δ β : ℝ) (hp : 0 ≤ β) (hd : δ ≤ β)
    (base : ∀ R : Graph d, ∀ S : Finset (Fin d), Free R S → l ≤ S.card →
      ∀ L : Tri, H R L ≤ β) (hc : Condition a χ F p l δ) :
    H Finset.univ 0 ≤ (d.choose 2 + 1 : ℝ)^p * β := by
  obtain ⟨R,L,ho⟩ := maximum_exists a χ F p
  have ht := ho Finset.univ 0
  rw [Finset.card_univ,show Fintype.card (Triangle.Index d) = d.choose 2 from Fintype.card_fin _] at ht
  rw [mul_comm,← div_le_iff₀ (by positivity)]
  refine ht.trans ?_
  have hb : H R L ≤ β := by
    by_contra! h
    have hn (S : Finset (Fin d)) (hs : l ≤ S.card) (hf : Free R S) :=
      h.not_ge (base R S hf hs L)
    have hr : R.Nonempty := by
      by_contra he
      rw [Finset.not_nonempty_iff_eq_empty] at he
      subst R
      exact hn Finset.univ (by simpa using hl) (by simp [Free])
    exact (total a χ F p pos R L ho hr).not_gt (hc R L ho (hd.trans_lt h) hn)
  rw [div_le_iff₀ (by positivity)]
  exact hb.trans (le_mul_of_one_le_right hp (one_le_pow₀ (by simp)))

end Delete

variable {P : Polynomial ℕ} (p : ℕ)

def SumBound (hr : ∀ k, r k ≤ dimension k) (l : ℕ → ℕ) (A : ∀ k, ViewObserver k) (δ : ℕ → ℝ) : Prop :=
  ∀ k (E : LayoutAt r k)
        (t : Recycle.Coins ((r k).choose 2) (Security.count k)) (i : Fin (Security.count k))
        (z : BatchTranscript (ZMod (modulus k)) (dimension k) (Security.count k)) (y : ZMod (modulus k)),
        let G := fun v x ↦
          (response (narrow k) (cutoff k) (native k) (publicSamples k) E (A k) (slots k (hr k))
            (0,v) t i z y x)^2
        Condition (cutoff k) (narrow k) G p (l k) (δ k)

local instance count_pos (k : ℕ) : NeZero (errorCount (native k) (dimension k) (publicSamples k)) :=
  ⟨by unfold errorCount publicSamples; omega⟩

theorem circular (lt : ∀ k, r k < dimension k)
    (lo : ∀ᶠ k in Filter.atTop, Core.width k ≤ r k)
    (hs : ∀ k, l k ≤ r k) (hl : Hard l)
    (δ : ℕ → ℝ) (hδ : negligible (fun k ↦ ENNReal.ofReal (δ k)))
    (A : ∀ k, ViewObserver k) (hd : Small A P)
    (he : SumBound p (fun k ↦ (lt k).le) l A δ) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (A k))) := by
  have hr := Suffix.raise hs (fun k ↦ (lt k).le) hl
  refine (TableGame.circular_iff lt A lo hd
    (IntervalCover.Circuit.hard_double.mpr
      (Dimension.raise_dimension (fun k ↦ (lt k).le) hr))).mpr ?_
  obtain ⟨ε,hε,hu⟩ := late P (fun k ↦ (lt k).le) hl
  let β := fun k ↦ max (max (δ k) (ε k)) 0
  have hb : negligible (fun k ↦ ENNReal.ofReal (β k)) := by
    refine negligible_of_le ?_ (negligible_add hδ hε)
    intro k
    simp only [β,ENNReal.ofReal_max,ENNReal.ofReal_zero,max_eq_left zero_le,Pi.add_apply]
    exact max_le le_self_add le_add_self
  let R : Polynomial ℕ := ((2 * (Polynomial.X+1)^5)^2 + 1)^p
  refine SearchFiber.decay_of_square _ (fun _ ↦ abs_nonneg _) (negligible_of_le ?_
    (negligible_polynomial_mul hb R))
  intro k
  let B := ((r k).choose 2 + 1 : ℝ)^p * β k
  have hp : 0 ≤ β k := le_max_right _ _
  have hp' : 0 ≤ B := by unfold B; positivity
  have hgap : |remaining lt A k| ≤ Real.sqrt B := by
    apply Bridge.gap_le (narrow k) (cutoff k) (native k) (publicSamples k) (A k)
      (enough k (lt k).le) (wideRadius k) (retries k) (lt k) (Real.sqrt_nonneg _)
    intro E t i z y
    let G := fun v x ↦
      (response (narrow k) (cutoff k) (native k) (publicSamples k) E (A k) (slots k (lt k).le)
        (0,v) t i z y x)^2
    have ht := full (cutoff k) (narrow k) G p (fun _ _ ↦ sq_nonneg _) (l k) (hs k)
      (δ k) (β k) hp ((le_max_left _ _).trans (le_max_left _ _))
      (fun T S hf hS L ↦ (hu k (A k) (hd k) E t i z y T S hf hS L).trans
        ((le_max_right _ _).trans (le_max_left _ _))) (he k E t i z y)
    have hz (s : Bits (r k)) : signal (q := modulus k) (cutoff k) Finset.univ s = Triangle.signal (cutoff k) s := by
      ext c
      simp [signal]
    simp only [mass,hz,payload,Prod.fst_zero,Prod.snd_zero,vecMul_zero,sub_zero,add_zero] at ht
    simpa only [Nat.cast_one,one_mul] using! select_bound
      (Pair.instanceDraw (r k) (auxCount k) (narrow k))
      (fun (_ : Fin 1) x ↦ response (narrow k) (cutoff k) (native k) (publicSamples k) E (A k)
        (slots k (lt k).le) (0,Triangle.signal (cutoff k) x.1) t i z y x)
      (fun _ ↦ 0) B (fun _ ↦ ht)
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hgap 2
  rw [Real.sq_sqrt hp'] at hsq
  refine le_trans (ENNReal.ofReal_le_ofReal hsq) ?_
  have hj : R.eval k = (dimension k ^ 2 + 1)^p := by
    simp [R,dimension, RecursiveFeatureBootstrapParameters.dimension,
      RecursiveFeaturePublicKeyParameters.dimension, binaryDimension, scale]
  rw [hj,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_right _ hp
  rw [Nat.cast_pow]
  apply pow_le_pow_left₀ (by positivity)
  exact_mod_cast Nat.add_le_add_right ((Nat.choose_le_pow (r k) 2).trans
    (Nat.pow_le_pow_left (lt k).le 2)) 1

theorem cubic_edge (hl : Hard Reorder.Block.cubic)
    (δ : ℕ → ℝ) (hδ : negligible (fun k ↦ ENNReal.ofReal (δ k)))
    (A : ∀ k, ViewObserver k) (hd : Small A P)
    (hm : SumBound p (fun k ↦ (Suffix.fits k).le) Reorder.Block.cubic A δ) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (A k))) := by
  have hs (k : ℕ) : Reorder.Block.cubic k ≤ blockSize k := by
    have := cubic_lt k
    unfold blockSize
    omega
  refine circular p Suffix.fits ?_ hs hl δ hδ A hd hm
  filter_upwards [Filter.eventually_ge_atTop 2] with k hk
  refine le_trans ?_ (hs k)
  rw [Core.width_eq k (by omega)]
  unfold Reorder.Block.cubic scale
  nlinarith [Nat.mul_le_mul_left ((k+1)^2) (show 3 ≤ k+1 by omega)]


end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.MaskCell.Block.TableGame.Shared.Edges
