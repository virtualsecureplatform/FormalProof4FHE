import FormalProof4FHE.LWE.GSWOneCircularMaskCellBridge

/-! # Discharging late gains using the removed coordinates as an LWE secret -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.MaskCell.Block.TableGame.Shared.Suffix
open Extrapolate Prediction Restriction GSWQuadraticPreimage GSWSelfKey GSWSampling
open Reorder.Block.Fixed Reorder.Block.Fixed.Circuit BoundedMoment Arithmetic Shared.Compose

section Finite
variable {q d m l : ℕ} [NeZero q] (χ : ProbComp (ZMod q))
local notation "Raw" j:arg => BatchTranscript (ZMod q) d j
local notation "Base" => Raw m
local notation "One" => Raw 1
local notation "Full" => Raw (m+2)
local notation "Test" => (Bits d → Base → One → ProbComp Bool)

theorem fixed_run (s : Bits d) (A B : Test) :
    evalDist (Twin.fixed χ (m+2) s >>= Shared.run (A s) (B s)) =
      evalDist (do
        let x ← Twin.fixed χ m s
        let u ← Twin.fixed χ 1 s
        let v ← Twin.fixed χ 1 s
        both (A s x) (B s x) u v) := by
  have hs := SharedRandomness.evalDist_bind_eq_of_evalDist_eq
    (TwoBlock.split_real_evalDist d m 2 (pure s) binaryEmbed χ)
    (fun x ↦ Function.uncurry (fun X ↦ Twin.run (both (A s X) (B s X)))
      (TwoBlock.toTranscriptPair x))
  simp only [LearningWithErrors.distr, TwoBlock.problem, TwoBlock.heterogeneousProblem,
    embeddedBatchProblem, bind_assoc, pure_bind] at hs
  simp only [Twin.fixed,bind_assoc,pure_bind]
  refine hs.trans ?_
  rw [evalDist_bind, ← FiniteProduct.evalDist_independent_uniform_product, ← evalDist_bind]
  simp only [bind_assoc,pure_bind]
  refine evalDist_bind_congr' _ fun X ↦ ?_
  rw [evalDist_bind_bind_swap]
  refine evalDist_bind_congr' _ fun f ↦ ?_
  let Y := (X, vecMul (binaryEmbed s) X + f)
  simpa only [Twin.fixed,bind_assoc,pure_bind] using! split_two χ s (both (A s Y) (B s Y))

variable (e : Fin l ⊕ Fin (d-l) ≃ Fin d)
local notation "Known" b:arg => join e Bool (fun _ ↦ false,b)

def Public (A : Test) := ∀ a b, A (join e Bool (a,b)) = A (Known b)

noncomputable def cross (A B : Test) :=
  delta (LearningWithErrors.distr (binary l (m+2) χ))
    (LearningWithErrors.uniformDistr (binary l (m+2) χ))
    (Prefix.padWith e (fun s ↦ Shared.run (A s) (B s)))

theorem cross_law (A B : Test) (ha : Public e A) (hb : Public e B) :
    cross χ e A B = expectation (Pair.instanceDraw d m χ)
      (fun x ↦ acceptance χ (A x.1) x * acceptance χ (B x.1) x) -
      expectation ($ᵗ Bits (d-l)) (fun b ↦ expectation ($ᵗ Base)
        (fun x ↦ score ($ᵗ One) (A (Known b) x) * score ($ᵗ One) (B (Known b) x))) := by
  let K := fun s ↦ Shared.run (A s) (B s)
  have hr := Prefix.realWith e χ K (fun a b ↦ by simp only [K,ha a b,hb a b])
  have hu := Prefix.uniformWith e χ K
  have h₁ : evalDist (Pair.instanceDraw d (m+2) χ >>= fun x ↦ K x.1 x.2) =
      evalDist (Pair.instanceDraw d m χ >>= fun x ↦ do
        let u ← Twin.fixed χ 1 x.1
        let v ← Twin.fixed χ 1 x.1
        both (A x.1 x.2) (B x.1 x.2) u v) := by
    simp only [Pair.instanceDraw,bind_assoc,pure_bind]
    refine evalDist_bind_congr' _ fun s ↦ ?_
    simpa only [Twin.fixed,bind_assoc,pure_bind] using! fixed_run χ s A B
  have h₂ (b : Bits (d-l)) : evalDist (($ᵗ Full) >>= K (Known b)) =
      evalDist (do
        let x ← $ᵗ Base
        let u ← $ᵗ One
        let v ← $ᵗ One
        both (A (Known b) x) (B (Known b) x) u v) := by
    have h := Shared.uniform χ (A (Known b)) (B (Known b))
    rw [show LearningWithErrors.uniformDistr (binary d (m+2) χ) = ($ᵗ Full) from
      AffineCircular.ordinary_uniformDistr_eq_uniformSample _ _ _ _ _] at h
    exact h
  unfold cross delta score
  unfold LearningWithErrors.realExperiment at hr
  unfold LearningWithErrors.randomExperiment at hu
  erw [probOutput_congr rfl (hr.trans h₁),probOutput_congr rfl hu]
  congr 1
  · rw [probOutput_bind_eq_sum_fintype]
    simp only [ENNReal.toReal_sum (fun _ _ ↦ ENNReal.mul_ne_top probOutput_ne_top probOutput_ne_top),
      ENNReal.toReal_mul,both_score]
    rfl
  rw [probOutput_bind_eq_sum_fintype]
  simp only [ENNReal.toReal_sum (fun _ _ ↦ ENNReal.mul_ne_top probOutput_ne_top probOutput_ne_top),
    ENNReal.toReal_mul]
  unfold expectation
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  erw [probOutput_congr rfl (h₂ b),probOutput_bind_eq_sum_fintype]
  simp only [ENNReal.toReal_sum (fun _ _ ↦ ENNReal.mul_ne_top probOutput_ne_top probOutput_ne_top),
    ENNReal.toReal_mul,both_score]
  rfl


theorem moment (A B : Test) (ha : Public e A) (hb : Public e B)
    (hu : ∀ s x, score ($ᵗ One) (A s x) = score ($ᵗ One) (B s x))
    (b : ℝ) (haa : |cross χ e A A| ≤ b) (hab : |cross χ e A B| ≤ b)
    (hbb : |cross χ e B B| ≤ b) :
    expectation (Pair.instanceDraw d m χ)
      (fun x ↦ (acceptance χ (A x.1) x - acceptance χ (B x.1) x)^2) ≤ 4*b := by
  rw [cross_law χ e A A ha ha] at haa
  rw [cross_law χ e A B ha hb] at hab
  rw [cross_law χ e B B hb hb] at hbb
  simp only [hu] at haa hab
  simp_rw [sub_sq,sq,mul_assoc,expectation_add,SquaredBias.expectation_sub,expectation_const_mul]
  linarith only [le_of_abs_le haa,le_of_abs_le hbb,(abs_le.mp hab).1]

theorem bound {w b : ℕ} (hq : q = 2^w) (A B : Test)
    (hc : ∀ s, Mixture (batch q d (m+2) w) (Shared.run (A s) (B s)) b)
    (β : ℝ) (hh : ∀ f : BatchTranscript (ZMod q) l (m+2) → Bool,
      Builds (batch q l (m+2) w) {f} ((d+1)*(m+2)*w*w+b) →
      LearningWithErrors.realAdvantage (binary l (m+2) χ) (fun x ↦ pure (f x)) ≤ β) :
    |cross χ e A B| ≤ β := by
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 4)
  unfold cross Prefix.padWith
  apply mixture
  intro u
  apply mixture
  intro V
  let T := binary l (m+2) χ
  let g := Dimension.expand e (u,V)
  obtain ⟨I,inst,p,f,hp,ht,hf,he⟩ := hc (Known u)
  have hm : Mixture (batch q l (m+2) w)
      (fun x ↦ Shared.run (A (Known u)) (B (Known u)) (g x)) ((d+1)*(m+2)*w*w+b) := by
    refine ⟨I,inst,p,fun i ↦ f i ∘ g,hp,ht,?_,fun x ↦ he (g x)⟩
    intro i
    have h := (hf i).subst g
    rw [show pull g {f i} = {f i ∘ g} from Set.image_singleton] at h
    exact .series (Dimension.prep e hq (u,V)) h
  obtain ⟨v,hv,hle⟩ := fix _ hm (LearningWithErrors.distr T) (LearningWithErrors.uniformDistr T)
  have hw := hh v hv
  rw [advantage_eq_boolDistAdvantage] at hw
  exact mul_le_mul_of_nonneg_left (hle.trans hw) (by norm_num)

omit [NeZero q] in
theorem erase (a : ℕ) (S : Finset (Fin d)) (s : Bits d) :
    rest (q := q) a S s = Triangle.signal a (Interaction.replace S s (fun _ ↦ false)) := by
  funext c
  obtain ⟨i,j,h,rfl⟩ := Triangle.covers c
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;>
    simp [rest,part,Triangle.signal_rank,Half.pair_rank,Interaction.replace,hi,hj,binaryEmbed]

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
local notation "Shift" s:arg => (Prod.fst L,rest a S s + Prod.snd L)

theorem translated (hj : Function.Injective j) :
    expectation (Pair.instanceDraw d m χ)
      (fun x ↦ (response χ a g p E D j (0,rest a S x.1 + payload L x.1) t i z y x)^2) =
    expectation (Pair.instanceDraw d m χ)
      (fun x ↦ (response χ a g p E D j (Shift x.1) t i z y x)^2) := by
  classical
  let V : Masks q d m := fun r ↦ Function.extend j (L.1 r) (fun _ ↦ 0)
  have hv (r u) : V r (j u) = L.1 r u := hj.extend_apply _ _ _
  have he (x : Bits d × Base) : Arithmetic.select j (0,rest a S x.1 + payload L x.1) (move V x).2 =
      Arithmetic.select j (Shift x.1) x.2 := by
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
  have hk (v : Out) : read a g p E D j (0,rest a S x.1 + payload L x.1) t i v (move V x).2 =
      read a g p E D j (Shift x.1) t i v x.2 := by
    funext u
    simp only [read,he]
  simp only [response,acceptance,show (move V x).1 = x.1 from rfl,hk]


theorem residual (hl : l ≤ S.card) (hj : Function.Injective j)
    (hq : q = 2^w) (hd : Mixture (stored g p n w) D b)
    (β : ℝ) (hh : ∀ f : BatchTranscript (ZMod q) l (m+2) → Bool,
      Builds (batch q l (m+2) w) {f} ((d+1)*(m+2)*w*w+
        (2*(countGates n d M w (adder w) 0+b)+1)) →
      LearningWithErrors.realAdvantage (binary l (m+2) χ) (fun x ↦ pure (f x)) ≤ β) :
    Shared.Compose.energy a χ (fun v x ↦ (response χ a g p E D j (0,v) t i z y x)^2) S L ≤ 4*β := by
  let K := fun (v : Out) (s : Bits d) ↦ Shared.read a g p E D j (Shift s) t i v
  have hp (v : Out) : Public (Interaction.layout hl) (K v) := by
    intro u r
    simp only [K,erase,Interaction.independent hl u r]
  have hb (v v' : Out) : |cross χ (Interaction.layout hl) (K v) (K v')| ≤ β :=
    bound χ _ hq _ _ (fun s ↦ pair_size a g p E D j (Shift s) t i v hq v' hd) β hh
  unfold Shared.Compose.energy branchValue
  rw [translated χ a g p E D j L t i z y S hj]
  exact moment χ (Interaction.layout hl) (K z) (K (z + (0,unitAt i y))) (hp _) (hp _)
    (fun s ↦ null a g p E D j (Shift s) t i z y) β (hb _ _) (hb _ _) (hb _ _)

end Finite

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
variable {r l : ℕ → ℕ} (P : Polynomial ℕ)

theorem padding (k : ℕ) (hr : r k ≤ dimension k) :
    (r k + 1) * (count k + count k) * width k * width k + P.eval k ≤
      (Reorder.Block.Fixed.Circuit.budget P).eval k := by
  rw [budget_eval]
  have h := Nat.mul_le_mul_right (width k)
    (Nat.mul_le_mul_right (width k) (Nat.mul_le_mul_right (count k) (Nat.add_le_add_right hr 1)))
  rw [mul_add,add_mul,add_mul]
  omega

theorem raise (h : ∀ k, l k ≤ r k) (hr : ∀ k, r k ≤ dimension k) (hl : Hard l) :
    Hard r := by
  intro Q F hf
  have hb (k : ℕ) : ∃ f : Input l k → Bool, Builds (inputs l k) {f} ((Reorder.Block.Fixed.Circuit.budget Q).eval k) ∧
      Reorder.Block.Fixed.Circuit.cost r k (F k) ≤ Reorder.Block.Fixed.Circuit.cost l k f := by
    let E := Prefix.splitAt (h k)
    have hc := Dimension.compile E (show modulus k = 2^width k by unfold modulus width; rfl) (hf k)
    let T := binary (l k) (count k + count k) (narrow k)
    obtain ⟨f,hf',he⟩ := fix _ hc (LearningWithErrors.distr T) (LearningWithErrors.uniformDistr T)
    refine ⟨f,hf'.budget (padding Q k (hr k)),?_⟩
    rw [Reorder.Block.Fixed.Circuit.cost,Reorder.Block.Fixed.Circuit.cost,Dimension.same E,
      advantage_eq_boolDistAdvantage,advantage_eq_boolDistAdvantage]
    exact he
  choose f hf' he using hb
  exact negligible_of_le (fun k ↦ ENNReal.ofReal_le_ofReal (he k))
    (hl (Reorder.Block.Fixed.Circuit.budget Q) f hf')

theorem late (hr : ∀ k, r k ≤ dimension k) (hl : Hard l) :
    ∃ ε : ℕ → ℝ, negligible (fun k ↦ ENNReal.ofReal (ε k)) ∧
      ∀ k (D : ViewObserver k), Within P k D → ∀ (E : LayoutAt r k)
        (t : Recycle.Coins ((r k).choose 2) (count k)) (i : Fin (count k))
        (z : BatchTranscript (ZMod (modulus k)) (dimension k) (count k)) (y : ZMod (modulus k)),
        let G := fun v x ↦
          (response (narrow k) (cutoff k) (native k) (publicSamples k) E D (slots k (hr k))
            (0,v) t i z y x)^2
        ∀ S : Finset (Fin (r k)), l k ≤ S.card → ∀ L : TableAt r k,
          Shared.Compose.energy (cutoff k) (narrow k) G S L ≤ ε k := by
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

/-- Only stages strictly before the LWE dimension need a separate bound. -/
def Early (hr : ∀ k, r k ≤ dimension k) (l : ℕ → ℕ) (δ : ℕ → ℝ) : Prop :=
  ∀ k (D : ViewObserver k), Within P k D → ∀ (E : LayoutAt r k)
        (t : Recycle.Coins ((r k).choose 2) (Security.count k)) (i : Fin (Security.count k))
        (z : BatchTranscript (ZMod (modulus k)) (dimension k) (Security.count k)) (y : ZMod (modulus k)),
        let G := fun v x ↦
          (response (narrow k) (cutoff k) (native k) (publicSamples k) E D (slots k (hr k))
            (0,v) t i z y x)^2
        ∀ S : Finset (Fin (r k)), S.card < l k → ∀ L : TableAt r k,
          Reach (cutoff k) S L → ∃ j ∉ S, ∃ b,
            gain (cutoff k) (narrow k) G S L j b ≤ δ k


theorem extend (hr : ∀ k, r k ≤ dimension k) (hl : Hard l)
    (δ : ℕ → ℝ) (hδ : negligible (fun k ↦ ENNReal.ofReal (δ k)))
    (he : Early P hr l δ) :
    ∃ η : ℕ → ℝ, negligible (fun k ↦ ENNReal.ofReal (η k)) ∧
      Bridge.GainBound P hr (fun _ ↦ 0) η := by
  obtain ⟨ε,hε,hu⟩ := late P hr hl
  refine ⟨fun k ↦ max (δ k) (ε k),?_,?_⟩
  · refine negligible_of_le ?_ (negligible_add hδ hε)
    intro k
    rw [ENNReal.ofReal_max,Pi.add_apply]
    exact max_le le_self_add le_add_self
  intro k D hd E t i z y G S hs L hL
  by_cases h : S.card < l k
  · obtain ⟨j,hj,b,hb⟩ := he k D hd E t i z y S h L hL
    exact ⟨j,hj,b,hb.trans (le_max_left _ _)⟩
  obtain ⟨j,_,hj⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := S) (t := Finset.univ)
    (by simpa using hs)
  refine ⟨j,hj,false,le_trans ?_ (le_max_right _ _)⟩
  have ht := hu k D hd E t i z y S (le_of_not_gt h) L
  refine le_trans ?_ ht
  rw [split_gain (cutoff k) (narrow k) G S L j false]
  apply le_add_of_nonneg_left
  unfold Shared.Compose.energy expectation
  exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)

/-- Binary LWE discharges the entire suffix of the elimination sequence. -/
theorem circular_of_early (lt : ∀ k, r k < dimension k)
    (lo : ∀ᶠ k in Filter.atTop, Core.width k ≤ r k)
    (hs : ∀ k, l k ≤ r k) (hl : Hard l)
    (δ : ℕ → ℝ) (hδ : negligible (fun k ↦ ENNReal.ofReal (δ k)))
    (he : Early P (fun k ↦ (lt k).le) l δ)
    (A : ∀ k, ViewObserver k) (hd : Small A P) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (A k))) := by
  have hr := raise hs (fun k ↦ (lt k).le) hl
  obtain ⟨η,hη,hb⟩ := extend P (fun k ↦ (lt k).le) hl δ hδ he
  refine (TableGame.circular_iff lt A lo hd
    (IntervalCover.Circuit.hard_double.mpr
      (Dimension.raise_dimension (fun k ↦ (lt k).le) hr))).mpr ?_
  exact Bridge.remaining_negligible P lt hr (fun _ ↦ 0) 1 (by simp) η hη hb A hd

def blockSize (k : ℕ) := dimension k - 1

theorem fits (k : ℕ) : blockSize k < dimension k := by
  have := cubic_lt k
  unfold blockSize
  omega

theorem cubic_early (hl : Hard Reorder.Block.cubic)
    (δ : ℕ → ℝ) (hδ : negligible (fun k ↦ ENNReal.ofReal (δ k)))
    (he : Early P (fun k ↦ (fits k).le) Reorder.Block.cubic δ)
    (A : ∀ k, ViewObserver k) (hd : Small A P) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (A k))) := by
  have hs (k : ℕ) : Reorder.Block.cubic k ≤ blockSize k := by
    have := cubic_lt k
    unfold blockSize
    omega
  refine circular_of_early P fits ?_ hs hl δ hδ he A hd
  filter_upwards [Filter.eventually_ge_atTop 2] with k hk
  refine le_trans ?_ (hs k)
  rw [Core.width_eq k (by omega)]
  unfold Reorder.Block.cubic scale
  nlinarith [Nat.mul_le_mul_left ((k+1)^2) (show 3 ≤ k+1 by omega)]

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.MaskCell.Block.TableGame.Shared.Suffix
