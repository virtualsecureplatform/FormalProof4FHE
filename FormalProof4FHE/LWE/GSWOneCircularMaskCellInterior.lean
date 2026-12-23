import FormalProof4FHE.LWE.GSWOneCircularMaskCellRelative

/-! # Erasing only edges internal to a growing set of secret coordinates -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.MaskCell.Block.TableGame.Shared.Interior
open Extrapolate Prediction Restriction GSWQuadraticPreimage GSWSelfKey GSWSampling
open Reorder.Block.Fixed Reorder.Block.Fixed.Circuit BoundedMoment Arithmetic Shared.Compose Shared.Suffix

section Finite
variable {q d m l : ℕ} [NeZero q] (χ : ProbComp (ZMod q))
local notation "Raw" j:arg => BatchTranscript (ZMod q) d j
local notation "Base" => Raw m
local notation "One" => Raw 1
local notation "Full" => Raw (m+2)

def outside (S : Finset (Fin d)) (i : Fin d) := decide (i ∉ S)

def fixedPart (a : ℕ) (S : Finset (Fin d)) (s : Bits d) : Raw (d.choose 2) :=
  tangent a (Interaction.replace S s (fun _ ↦ false))

omit [NeZero q] in
theorem exact (a : ℕ) (S : Finset (Fin d)) (s : Bits d) :
    payload (q := q) (fixedPart a S s) s = part a s (outside S) := by
  have he : Interaction.replace S s (fun _ ↦ false) = record s (outside S) := by
    funext i
    by_cases hi : i ∈ S <;> simp [Interaction.replace,record,outside,hi]
  rw [fixedPart,he,exact_part]

def slide (V : Bits d → Masks q d m) (x : Bits d × Base) := move (V x.1) x

theorem slide_law (V : Bits d → Masks q d m) :
    evalDist (slide V <$> Pair.instanceDraw d m χ) = evalDist (Pair.instanceDraw d m χ) := by
  simp only [Pair.instanceDraw,map_eq_bind_pure_comp,Function.comp_def,bind_assoc,pure_bind]
  refine evalDist_bind_congr' _ fun s ↦ ?_
  let T := Equiv.addRight (V s)
  conv_rhs => rw [← evalDist_bind_bijective_uniform_cross T T.bijective]
  refine evalDist_bind_congr' _ fun A ↦ ?_
  refine evalDist_bind_congr' _ fun f ↦ ?_
  simp only [slide,move,T,Equiv.coe_addRight,vecMul_add,add_right_comm (vecMul (binaryEmbed s) A)]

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

def shift (s : Bits d) := fixedPart a S s + L

omit [NeZero q] in
theorem phase (s : Bits d) :
    payload (shift a L S s) s = part a s (outside S) + payload L s := by
  rw [← exact]
  simp only [payload,shift,Prod.fst_add,Prod.snd_add,vecMul_add]
  abel

theorem translated (hj : Function.Injective j) :
    expectation (Pair.instanceDraw d m χ)
      (fun x ↦ (response χ a g p E D j (0,part a x.1 (outside S) + payload L x.1) t i z y x)^2) =
    expectation (Pair.instanceDraw d m χ)
      (fun x ↦ (response χ a g p E D j (shift a L S x.1) t i z y x)^2) := by
  classical
  simp_rw [← phase]
  let V : Bits d → Masks q d m := fun s r ↦ Function.extend j ((shift a L S s).1 r) (fun _ ↦ 0)
  have hv (s r u) : V s r (j u) = (shift a L S s).1 r u := hj.extend_apply _ _ _
  have he (x : Bits d × Base) : Arithmetic.select j (0,payload (shift a L S x.1) x.1) (slide V x).2 =
      Arithmetic.select j (shift a L S x.1) x.2 := by
    apply Prod.ext
    · ext r u
      simp [Arithmetic.select,slide,move,hv]
    funext u
    have hm : vecMul (binaryEmbed x.1) (V x.1) (j u) =
        vecMul (binaryEmbed x.1) (shift a L S x.1).1 u := by simp [vecMul,dotProduct,hv]
    simp only [Arithmetic.select,slide,move,payload,Pi.add_apply,Pi.sub_apply,hm]
    abel
  conv_lhs => rw [← expectation_congr_evalDist (slide_law χ V),expectation_map]
  apply congrArg (expectation _)
  funext x
  have hk (v : Out) : read a g p E D j (0,payload (shift a L S x.1) x.1) t i v (slide V x).2 =
      read a g p E D j (shift a L S x.1) t i v x.2 := by
    funext u
    simp only [read,he]
  simp only [response,acceptance,show (slide V x).1 = x.1 from rfl,hk]

noncomputable def mass (F : Recycle.Vec q (d.choose 2) → Bits d × BatchTranscript (ZMod q) d m → ℝ)
    (S : Finset (Fin d)) (L : Tri) :=
  expectation (Pair.instanceDraw d m χ) (fun x ↦ F (part a x.1 (outside S) + payload L x.1) x)

theorem residual (hl : l ≤ S.card) (hj : Function.Injective j)
    (hq : q = 2^w) (hd : Mixture (stored g p n w) D b)
    (β : ℝ) (hh : ∀ f : BatchTranscript (ZMod q) l (m+2) → Bool,
      Builds (batch q l (m+2) w) {f} ((d+1)*(m+2)*w*w+
        (2*(countGates n d M w (adder w) 0+b)+1)) →
      LearningWithErrors.realAdvantage (binary l (m+2) χ) (fun x ↦ pure (f x)) ≤ β) :
    mass χ a (fun v x ↦ (response χ a g p E D j (0,v) t i z y x)^2) S L ≤ 4*β := by
  let K := fun (v : Out) (s : Bits d) ↦ Shared.read a g p E D j (shift a L S s) t i v
  have hp (v : Out) : Public (Interaction.layout hl) (K v) := by
    intro u r
    simp only [K,shift,fixedPart,Interaction.independent hl u r]
  have hb (v v' : Out) : |cross χ (Interaction.layout hl) (K v) (K v')| ≤ β :=
    bound χ _ hq _ _ (fun s ↦ pair_size a g p E D j (shift a L S s) t i v hq v' hd) β hh
  unfold mass
  rw [translated χ a g p E D j L t i z y S hj]
  exact moment χ (Interaction.layout hl) (K z) (K (z + (0,unitAt i y))) (hp _) (hp _)
    (fun s ↦ null a g p E D j (shift a L S s) t i z y) β (hb _ _) (hb _ _) (hb _ _)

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
        ∀ S : Finset (Fin (r k)), l k ≤ S.card → ∀ L : TableAt r k,
          mass (narrow k) (cutoff k) G S L ≤ ε k := by
  let Q := Reorder.Block.Fixed.Circuit.budget (Shared.size P)
  choose f hf hmax using maximum l Q
  let b := fun k ↦ Reorder.Block.Fixed.Circuit.cost l k (f k)
  refine ⟨fun k ↦ 4*b k,?_,?_⟩
  · refine negligible_of_le ?_ (negligible_polynomial_mul (hl Q f hf) 4)
    intro k
    rw [Polynomial.eval_ofNat,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      Nat.cast_ofNat]
  intro k D hd E t i z y G S hs L
  have hj : Function.Injective (slots k (hr k)) :=
    fun _ _ ha ↦ Fin.ext (congrArg (Fin.val (n := auxCount k)) ha)
  apply residual (narrow k) (cutoff k) (native k) (publicSamples k) E D _ L t i z y S hs hj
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


section Grow
variable {q d m : ℕ} [NeZero q] (a : ℕ) (χ : ProbComp (ZMod q))
  (F : Recycle.Vec q (d.choose 2) → Bits d × BatchTranscript (ZMod q) d m → ℝ)
local notation "Tri" => BatchTranscript (ZMod q) d (d.choose 2)
local notation "H" => mass χ a F

def addEdges (S : Finset (Fin d)) (i : Fin d) (b : Bool) : Tri :=
  patch a (insert i S)ᶜ i b

omit [NeZero q] in
theorem correct (S : Finset (Fin d)) (L : Tri) (i : Fin d) (hi : i ∉ S) (s : Bits d) :
    part a s (outside S) + payload L s =
    part a s (outside (insert i S)) + payload (L + addEdges a S i (s i)) s := by
  have hh := Shared.Compose.step a (insert i S)ᶜ i s L
  have h₁ : insert i (insert i S)ᶜ = Sᶜ := by
    ext j
    by_cases he : j = i <;> simp [he,hi]
  have h₂ (T : Finset (Fin d)) : rest (q := q) a Tᶜ s =
      Triangle.signal a s - part a s (outside T) := by
    unfold outside
    simp [rest]
  rw [h₁,h₂,h₂] at hh
  unfold addEdges
  linear_combination (norm := abel) hh

inductive Built (a : ℕ) : Finset (Fin d) → Tri → Prop
  | start : Built a ∅ 0
  | grow {S : Finset (Fin d)} {L : Tri} (i : Fin d) (hi : i ∉ S) (b : Bool) :
      Built a S L → Built a (insert i S) (L + addEdges a S i b)

theorem two (pos : ∀ v x, 0 ≤ F v x) (S : Finset (Fin d)) (L : Tri)
    (i : Fin d) (hi : i ∉ S) :
    H S L ≤ H (insert i S) (L + addEdges a S i true) +
      H (insert i S) (L + addEdges a S i false) := by
  unfold mass
  rw [← expectation_add]
  apply Span.mono_E
  intro x
  rw [correct a S L i hi x.1]
  cases x.1 i
  · exact le_add_of_nonneg_left (pos _ _)
  · exact le_add_of_nonneg_right (pos _ _)

def Advance (l h : ℕ) (δ : ℝ) : Prop :=
  ∀ S : Finset (Fin d), h ≤ S.card → S.card < l → ∀ L : Tri, Built a S L →
    δ < H S L → ∃ i ∉ S, ∃ b, (S.card+1 : ℝ) * H S L ≤
      (S.card+2 : ℝ) * H (insert i S) (L + addEdges a S i b)

theorem grow_bound (pos : ∀ v x, 0 ≤ F v x) (l : ℕ) (hl : l ≤ d)
    (δ β : ℝ) (hp : 0 ≤ β) (hd : δ ≤ β)
    (base : ∀ S : Finset (Fin d), l ≤ S.card → ∀ L : Tri, H S L ≤ β)
    (h : ℕ) (hn : Advance a χ F l h δ) :
    H ∅ 0 ≤ 2^h * (l+1 : ℝ) * β := by
  have aux (k : ℕ) (S : Finset (Fin d)) (hk : S.card + k = l) (L : Tri) (hb : Built a S L) :
      (S.card+1 : ℝ) * H S L ≤ 2^(h-S.card) * (l+1 : ℝ) * β := by
    induction k generalizing S L with
    | zero =>
      have hs : S.card = l := by omega
      refine (mul_le_mul_of_nonneg_left (base S hs.ge L) (add_nonneg (Nat.cast_nonneg _) zero_le_one)).trans ?_
      rw [hs]
      exact mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))) hp
    | succ k ih =>
      have recBound (i : Fin d) (hi : i ∉ S) (b : Bool) :
          (S.card+2 : ℝ) * H (insert i S) (L + addEdges a S i b) ≤
          2^(h-(S.card+1)) * (l+1 : ℝ) * β := by
        have he := Finset.card_insert_of_notMem hi
        have h₁ := ih (insert i S) (by omega) (L + addEdges a S i b) (.grow i hi b hb)
        rw [he,Nat.cast_add,Nat.cast_one,add_assoc,one_add_one_eq_two] at h₁
        exact h₁
      by_cases hh : S.card < h
      · obtain ⟨i,_,hi⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := S) (t := Finset.univ)
          (by simp; omega)
        have ht := mul_le_mul_of_nonneg_left (two a χ F pos S L i hi)
          (add_nonneg (Nat.cast_nonneg S.card) (by norm_num : (0:ℝ) ≤ 2))
        have hz : 0 ≤ H S L := by
          unfold mass expectation
          exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (pos _ _)
        rw [show h-S.card = h-(S.card+1)+1 by omega,pow_succ]
        linarith only [ht,hz,recBound i hi true,recBound i hi false]
      rw [Nat.sub_eq_zero_of_le (le_of_not_gt hh),pow_zero,one_mul]
      by_cases ht : H S L ≤ δ
      · refine (mul_le_mul_of_nonneg_left (ht.trans hd) (add_nonneg (Nat.cast_nonneg _) zero_le_one)).trans ?_
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show S.card+1 ≤ l+1 by omega)) hp
      obtain ⟨i,hi,b,he⟩ := hn S (le_of_not_gt hh) (by omega) L hb (lt_of_not_ge ht)
      have hw := recBound i hi b
      rw [Nat.sub_eq_zero_of_le (by omega),pow_zero,one_mul] at hw
      exact he.trans hw
  simpa only [Finset.card_empty,Nat.cast_zero,zero_add,one_mul,Nat.sub_zero] using aux l ∅ (by simp) 0 .start

omit [NeZero q] in
theorem unchanged (S : Finset (Fin d)) (i : Fin d) (hi : i ∉ S) (b : Bool)
    (L : Tri) (s : Bits d) (c : Fin (d.choose 2))
    (hc : (Half.pair c).1 ∉ insert i S ∨ (Half.pair c).2 ∉ insert i S) :
    (part (q := q) a s (outside (insert i S)) + payload (L + addEdges (q := q) a S i b) s : Recycle.Vec q (d.choose 2)) c =
      (part (q := q) a s (outside S) + payload L s) c := by
  rw [correct a S L i hi]
  have hw (v : Bool) : payload (L + addEdges a S i v) s c = payload L s c := by
    have hh : ¬ ((Half.pair c).1 ∉ (insert i S)ᶜ ∧ (Half.pair c).2 ∉ (insert i S)ᶜ) := by
      simp only [Finset.mem_compl,not_not]
      tauto
    change L.2 c + (addEdges a S i v : Tri).2 c -
      ∑ x, binaryEmbed s x * (L.1 x c + (addEdges a S i v : Tri).1 x c) =
        L.2 c - ∑ x, binaryEmbed s x * L.1 x c
    simp only [addEdges,patch,hh,↓reduceIte,add_zero]
  simp only [Pi.add_apply,hw]

end Grow

variable {P : Polynomial ℕ}

def LocalSteps (hr : ∀ k, r k ≤ dimension k) (l h : ℕ → ℕ) (A : ∀ k, ViewObserver k) (δ : ℕ → ℝ) : Prop :=
  ∀ k (E : LayoutAt r k)
        (t : Recycle.Coins ((r k).choose 2) (Security.count k)) (i : Fin (Security.count k))
        (z : BatchTranscript (ZMod (modulus k)) (dimension k) (Security.count k)) (y : ZMod (modulus k)),
        let G := fun v x ↦
          (response (narrow k) (cutoff k) (native k) (publicSamples k) E (A k) (slots k (hr k))
            (0,v) t i z y x)^2
        Advance (cutoff k) (narrow k) G (l k) (h k) (δ k)

local instance count_pos (k : ℕ) : NeZero (errorCount (native k) (dimension k) (publicSamples k)) :=
  ⟨by unfold errorCount publicSamples; omega⟩

theorem circular (lt : ∀ k, r k < dimension k)
    (lo : ∀ᶠ k in Filter.atTop, Core.width k ≤ r k)
    (hs : ∀ k, l k ≤ r k) (hl : Hard l)
    (h : ℕ → ℕ) (Q : Polynomial ℕ) (hq : ∀ k, 2^(h k) ≤ Q.eval k)
    (δ : ℕ → ℝ) (hδ : negligible (fun k ↦ ENNReal.ofReal (δ k)))
    (A : ∀ k, ViewObserver k) (hd : Small A P)
    (he : LocalSteps (fun k ↦ (lt k).le) l h A δ) :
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
  let R : Polynomial ℕ := Q * (2 * (Polynomial.X+1)^5 + 1)
  refine SearchFiber.decay_of_square _ (fun _ ↦ abs_nonneg _) (negligible_of_le ?_
    (negligible_polynomial_mul hb R))
  intro k
  let B := (2:ℝ)^h k * (l k + 1 : ℝ) * β k
  have hp : 0 ≤ β k := le_max_right _ _
  have hp' : 0 ≤ B := by unfold B; positivity
  have hgap : |remaining lt A k| ≤ Real.sqrt B := by
    apply Bridge.gap_le (narrow k) (cutoff k) (native k) (publicSamples k) (A k)
      (enough k (lt k).le) (wideRadius k) (retries k) (lt k) (Real.sqrt_nonneg _)
    intro E t i z y
    let G := fun v x ↦
      (response (narrow k) (cutoff k) (native k) (publicSamples k) E (A k) (slots k (lt k).le)
        (0,v) t i z y x)^2
    have ht := grow_bound (cutoff k) (narrow k) G (fun _ _ ↦ sq_nonneg _) (l k) (hs k)
      (δ k) (β k) hp ((le_max_left _ _).trans (le_max_left _ _))
      (fun S hS L ↦ (hu k (A k) (hd k) E t i z y S hS L).trans
        ((le_max_right _ _).trans (le_max_left _ _))) (h k) (he k E t i z y)
    have hz (s : Bits (r k)) : part (q := modulus k) (cutoff k) s (outside ∅) = Triangle.signal (cutoff k) s := by
      ext c
      simp [part,outside]
    simp only [mass,hz,payload,Prod.fst_zero,Prod.snd_zero,
      vecMul_zero,sub_zero,add_zero] at ht
    simpa only [Nat.cast_one,one_mul] using! select_bound
      (Pair.instanceDraw (r k) (auxCount k) (narrow k))
      (fun (_ : Fin 1) x ↦ response (narrow k) (cutoff k) (native k) (publicSamples k) E (A k)
        (slots k (lt k).le) (0,Triangle.signal (cutoff k) x.1) t i z y x)
      (fun _ ↦ 0) B (fun _ ↦ ht)
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hgap 2
  rw [Real.sq_sqrt hp'] at hsq
  refine le_trans (ENNReal.ofReal_le_ofReal hsq) ?_
  have hj : R.eval k = Q.eval k * (dimension k + 1) := by
    simp [R,dimension, RecursiveFeatureBootstrapParameters.dimension,
      RecursiveFeaturePublicKeyParameters.dimension, binaryDimension, scale]
  rw [hj,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_right _ hp
  exact_mod_cast Nat.mul_le_mul (hq k) (Nat.add_le_add_right ((hs k).trans (lt k).le) 1)

theorem cubic_local (hl : Hard Reorder.Block.cubic)
    (h : ℕ → ℕ) (Q : Polynomial ℕ) (hq : ∀ k, 2^(h k) ≤ Q.eval k)
    (δ : ℕ → ℝ) (hδ : negligible (fun k ↦ ENNReal.ofReal (δ k)))
    (A : ∀ k, ViewObserver k) (hd : Small A P)
    (hm : LocalSteps (fun k ↦ (Suffix.fits k).le) Reorder.Block.cubic h A δ) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (A k))) := by
  have hs (k : ℕ) : Reorder.Block.cubic k ≤ blockSize k := by
    have := cubic_lt k
    unfold blockSize
    omega
  refine circular Suffix.fits ?_ hs hl h Q hq δ hδ A hd hm
  filter_upwards [Filter.eventually_ge_atTop 2] with k hk
  refine le_trans ?_ (hs k)
  rw [Core.width_eq k (by omega)]
  unfold Reorder.Block.cubic scale
  nlinarith [Nat.mul_le_mul_left ((k+1)^2) (show 3 ≤ k+1 by omega)]


end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.MaskCell.Block.TableGame.Shared.Interior
