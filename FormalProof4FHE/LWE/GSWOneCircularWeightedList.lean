import FormalProof4FHE.LWE.GSWOneCircularWeightedExternal
import FormalProof4FHE.LWE.GSWOneCircularReorderCross

/-! # Secret-dependent selection from a list of translations of the weighted table -/

open Matrix OracleComp
open scoped FormalProof4FHE ENNReal BigOperators

namespace FormalProof4FHE.LWE.GSWOneCircular.Triangle.FreeMask.Extract.HighRow.ListShift
open Recycle Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open GSWSelfKey Extrapolate GSWQuadraticPreimage
open Tangent.Clique.Direct.Reorder.Block.Fixed (both both_eq)
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open IntervalCover.Circuit (HardAt)

section Generic
variable {q n w b : ℕ} [NeZero q]
local notation "R" => Nat.choose n 2
local notation "Raw" => BatchTranscript (ZMod q) n (n.choose 2)
local notation "Wide" => BatchTranscript (ZMod q) n (R+R)
local notation "Src" => Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.batch q n R w
local notation "Dst" => Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.batch q n (R+R) w

def shifted (K : Raw → ProbComp Bool) (z : Raw) (x : Raw) := K (x + z)

def cost (n w r b : ℕ) := 2 * ((n+1)*r*w*adder w + b) + 1

omit [NeZero q] in
theorem pair (hq : q = 2^w) {K : Raw → ProbComp Bool} (hk : Mixture Src K b)
    (z t : Raw) :
    Mixture Dst (Tangent.Twin.run (both (shifted K z) (shifted K t))) (cost n w R b) := by
  obtain ⟨I,inst,c,f,hc,ht,hf,he⟩ := hk
  have prep (j : Fin R → Fin (R+R)) (y : Raw) (i : I) :
      Builds Dst {f i ∘ select j y} ((n+1)*R*w*adder w + b) := by
    have hs := (hf i).subst (select j y)
    rw [show pull (select j y) {f i} = {f i ∘ select j y} from Set.image_singleton] at hs
    exact .series (bundle (selected_size hq j y)) hs
  let L := select (Fin.castAdd R) z
  let J := select (Fin.natAdd R) t
  refine ⟨I × I,inferInstance, fun i ↦ c i.1 * c i.2,
    fun i x ↦ f i.1 (L x) && f i.2 (J x),fun _ ↦ mul_nonneg (hc _) (hc _),?_,?_,?_⟩
  · rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum,ht,mul_one]
  · intro i
    rw [cost,two_mul]
    exact combine (prep _ z i.1) (prep _ t i.2) (· && ·)
  · intro x
    change Sketch.accept (both K K (L x) (J x)) = _
    rw [both_eq,he,he,Fintype.sum_prod_type,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [and_eq]
    ring

theorem pad {d m l : ℕ} (χ : ProbComp (ZMod q)) (h : m ≤ l)
    (f : BatchTranscript (ZMod q) d m → Bool)
    (hf : Builds (Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.batch q d m w) {f} b) :
    ∃ g, Builds (Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.batch q d l w) {g} b ∧
      LearningWithErrors.realAdvantage (binary d m χ) (fun x ↦ pure (f x)) =
      LearningWithErrors.realAdvantage (binary d l χ) (fun x ↦ pure (g x)) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
  exact Gates.extend r χ f hf

theorem uniform (K : Raw → ProbComp Bool) (z : Raw) :
    score ($ᵗ Raw) (shifted K z) = score ($ᵗ Raw) (shifted K 0) := by
  unfold score shifted
  simp only [add_zero]
  rw [probOutput_congr rfl (evalDist_bind_bijective_uniform_cross _
    (AddGroup.addRight_bijective z) K)]

end Generic

open Tangent.Clique.Direct
variable (O : ∀ k, ViewObserver k) (k : ℕ)
local notation "D" => dimension k
local notation "Q" => modulus k
local notation "R" => Nat.choose (dimension k) 2
local notation "M" => count k
local notation "W" => width k
local notation "Raw" => BatchTranscript (ZMod Q) D R
local notation "Bits" => Fin D → Bool
local notation "Inputs" => IntervalCover.Circuit.sources samples k
local notation "expense" => IntervalCover.Circuit.expense samples k

noncomputable def budget (P : Polynomial ℕ) :=
  let n := Flip.Original.size
  let w := (Polynomial.X + 1 : Polynomial ℕ)^2
  2 * ((n+1)*n^2*w*(w*(4*w+2)) + Gates.polynomial P) + 1

theorem fits (P : Polynomial ℕ) :
    cost D W R (Gates.gateCount D M R W (P.eval k)) ≤ (budget P).eval k := by
  have hs : R ≤ D ^ 2 := by
    rw [Nat.choose_two_right, sq]
    exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  refine le_trans (b := cost D W (D^2) ((Gates.polynomial P).eval k)) ?_ ?_
  · unfold cost
    have h := Gates.gate_bound k P
    gcongr
  simp only [budget, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one,
    Polynomial.eval_ofNat, Polynomial.eval_pow, Polynomial.eval_X, Flip.Original.size_eq]
  exact le_rfl

theorem room : R + R ≤ samples k + M := by
  have h : R ≤ D ^ 2 := by
    rw [Nat.choose_two_right, sq]
    exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  refine Nat.add_le_add_left (h.trans ?_) _
  unfold count GSWSampling.errorCount native
  rw [sq]
  exact le_add_left (Nat.mul_le_mul_left _ ((Nat.le_succ _).trans
    (Nat.le_mul_of_pos_right _ (by unfold scale; positivity))))

noncomputable def gain (B : Coeff k) (s : Bits) (z : Raw) :=
  score (Tangent.Twin.fixed (narrow k) R s) (shifted (FreeMask.check k O B) z) -
  score (Tangent.Twin.fixed (narrow k) R s) (shifted (FreeMask.check k O B) 0)

theorem simultaneous {P : Polynomial ℕ} (hd : Small O P) :
    ∃ f, Builds Inputs {f} ((budget P).eval k) ∧
      ∀ B z, (𝔼 s, gain O k B s z ^ 2) ≤ 4 * expense f := by
  classical
  let A := Finset.univ.filter (fun f : IntervalCover.Circuit.Input samples k → Bool ↦
    Builds Inputs {f} ((budget P).eval k))
  have hn : A.Nonempty := ⟨fun _ ↦ false, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,.budget (.constant _ _) (Nat.zero_le _)⟩⟩
  obtain ⟨f,hf,hh⟩ := Finset.exists_max_image A expense hn
  refine ⟨f,(Finset.mem_filter.mp hf).2,?_⟩
  intro B z
  let K := FreeMask.check k O B
  by_cases h : IsUnit B
  · have hk : Mixture (Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.batch Q D R W) K
        (Gates.gateCount D M R W (P.eval k)) := by
      have hd' := Gates.fixed (show Q = 2^W by unfold modulus width; rfl) (cutoff k)
        (native k) (publicSamples k) (O k) (MixedBasis.expand (project k h.unit)) 0
        (wideRadius k) (retries k) (hd k)
      have eq : K = MixedBasis.test (MixedBasis.expand (project k h.unit)) (cutoff k)
          (native k) (publicSamples k) (wideRadius k) (retries k) (O k) := by
        funext x
        unfold K FreeMask.check
        rw [dite_eq_left h]
      rw [eq]
      simpa only [add_zero, Prod.mk.eta] using hd'
    let L := binary D (R+R) (narrow k)
    have hb (x y : Raw) : |delta (LearningWithErrors.distr L) (LearningWithErrors.uniformDistr L)
        (Tangent.Twin.run (both (shifted K x) (shifted K y)))| ≤ expense f := by
      have hm := pair (show Q = 2^W by unfold modulus width; rfl) hk x y
      obtain ⟨g,hg,he⟩ := fix _ hm (LearningWithErrors.distr L) (LearningWithErrors.uniformDistr L)
      obtain ⟨t,ht,ht'⟩ := pad (narrow k) (room k) g hg
      refine he.trans (le_trans ?_ (hh t (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,ht.budget (fits k P)⟩)))
      unfold IntervalCover.Circuit.expense
      rw [← ht', advantage_eq_boolDistAdvantage]
      exact le_rfl
    exact contrast_bound (narrow k) _ _ (uniform K z) _ (hb z z) (hb z 0) (hb 0 0)
  · have ez (s : Bits) : gain O k B s z = 0 := by
      unfold gain shifted FreeMask.check
      simp only [dite_eq_right h, sub_self]
    simp only [ez, zero_pow (by decide : 2 ≠ 0), Finset.expect_const Finset.univ_nonempty]
    rw [IntervalCover.Circuit.expense, advantage_eq_boolDistAdvantage]
    exact mul_nonneg (by norm_num) (abs_nonneg _)

theorem selected {ι : Type} [Fintype ι] (B : Coeff k)
    (T : ι → Raw) (pick : (Fin D → Bool) → ι) {e : ℝ}
    (h : ∀ z, (𝔼 s, gain O k B s z ^ 2) ≤ e) :
    (𝔼 s, |gain O k B s (T (pick s))|)^2 ≤ Fintype.card ι * e := by
  refine (Moment.mean_square _).trans ?_
  simp only [sq_abs]
  calc
    _ ≤ 𝔼 s, ∑ j, gain O k B s (T j)^2 :=
      Finset.expect_le_expect fun s _ ↦
        Finset.single_le_sum (fun j _ ↦ sq_nonneg (gain O k B s (T j))) (Finset.mem_univ (pick s))
    _ ≤ _ := by
      rw [Finset.expect_sum_comm]
      simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
        Finset.sum_le_sum (s := Finset.univ) (fun j _ ↦ h (T j))

noncomputable def response (B : Coeff k) (s : Bits) (z : Raw) :=
  score (Tangent.Twin.fixed (narrow k) R s) (shifted (FreeMask.check k O B) z)

theorem center (B : Coeff k) (s : Bits) :
    (𝔼 z, response O k B s z) = Pr[= true | ideal k O B].toReal := by
  let S := Tangent.Twin.fixed (narrow k) R s
  let K := FreeMask.check k O B
  have he (x : Raw) : evalDist (($ᵗ Raw) >>= fun z ↦ K (x+z)) = evalDist (($ᵗ Raw) >>= K) :=
    evalDist_bind_bijective_uniform_cross _ (AddGroup.addLeft_bijective x) K
  have hu : evalDist (($ᵗ Raw) >>= fun z ↦ S >>= shifted K z) = evalDist (($ᵗ Raw) >>= K) := by
    rw [evalDist_bind_bind_swap]
    conv_rhs => rw [← SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero S (by simp)]
    exact evalDist_bind_congr' _ he
  unfold ideal randomTable
  rw [← probOutput_congr rfl hu, Projection.average]
  rfl

noncomputable def exactShift (k : ℕ) (B : Coeff k) (s : Fin (dimension k) → Bool) :
    BatchTranscript (ZMod (modulus k)) (dimension k) ((dimension k).choose 2) :=
  (0, signal (cutoff k) s ᵥ* B)

theorem original (B : Coeff k) :
    Pr[= true | play k O B].toReal = 𝔼 s, response O k B s (exactShift k B s) := by
  simp only [play, FreeMask.draw, bind_assoc, pure_bind]
  rw [Projection.average]
  refine Finset.expect_congr rfl fun s _ ↦ ?_
  unfold response score
  apply congrArg ENNReal.toReal
  apply probOutput_congr rfl
  simp only [Tangent.Twin.fixed, bind_assoc, pure_bind, shifted, exactShift, Prod.mk_add_mk,
    add_zero, encode, Recycle.batch, add_assoc]
  rw [evalDist_bind_bind_swap]
  conv_rhs => rw [← evalDist_bind_bijective_uniform_cross rows rows.bijective]

theorem bias_bound (B : Coeff k) {e : ℝ}
    (h : ∀ z, (𝔼 s, gain O k B s z ^ 2) ≤ e) :
    (𝔼 s, |response O k B s 0 - Pr[= true | ideal k O B].toReal|)^2 ≤ e := by
  refine (Moment.mean_square _).trans ?_
  simp only [sq_abs]
  have hp (s : Bits) : (response O k B s 0 - Pr[= true | ideal k O B].toReal)^2 ≤
      𝔼 z, gain O k B s z ^ 2 := by
    rw [← center O k B s, ← neg_sub, neg_sq]
    have he : (𝔼 z, response O k B s z) - response O k B s 0 = 𝔼 z, gain O k B s z := by
      unfold gain response
      rw [Finset.expect_sub_distrib, Finset.expect_const Finset.univ_nonempty]
    rw [he]
    exact Moment.mean_square _
  refine (Finset.expect_le_expect fun s _ ↦ hp s).trans ?_
  rw [Finset.expect_comm]
  exact Finset.expect_le Finset.univ_nonempty fun z _ ↦ h z

structure Menu (k l : ℕ) where
  choices : Coeff k → Fin l →
    BatchTranscript (ZMod (modulus k)) (dimension k) ((dimension k).choose 2)
  pick : Coeff k → (Fin (dimension k) → Bool) → Fin l

variable {l : ℕ} (T : Menu k l)

noncomputable def loss :=
  𝔼 B, 𝔼 s, |response O k B s (T.choices B (T.pick B s)) - Pr[= true | ideal k O B].toReal|

theorem loss_sq {e : ℝ} (h : ∀ B z, (𝔼 s, gain O k B s z ^ 2) ≤ e) :
    loss O k T ^ 2 ≤ 2 * ((l:ℝ) * e + e) := by
  refine (Moment.mean_square _).trans (Finset.expect_le Finset.univ_nonempty fun B _ ↦ ?_)
  have h1 := selected O k B (T.choices B) (T.pick B) (h B)
  rw [Fintype.card_fin] at h1
  have h2 := bias_bound O k B (h B)
  let a := 𝔼 s, |gain O k B s (T.choices B (T.pick B s))|
  let b := 𝔼 s, |response O k B s 0 - Pr[= true | ideal k O B].toReal|
  refine le_trans (b := (a+b)^2) (pow_le_pow_left₀
    (Finset.expect_nonneg fun _ _ ↦ abs_nonneg _) ?_ _) ?_
  · unfold a b
    rw [← Finset.expect_add_distrib]
    exact Finset.expect_le_expect fun s _ ↦ abs_sub_le _ (response O k B s 0) _
  · change a ^ 2 ≤ _ at h1
    change b ^ 2 ≤ _ at h2
    nlinarith [sq_nonneg (a-b)]

noncomputable def residual :=
  |𝔼 B, 𝔼 s, (response O k B s (exactShift k B s) -
    response O k B s (T.choices B (T.pick B s)))|

theorem compare : |FreeMask.expense k O - residual O k T| ≤ loss O k T := by
  unfold FreeMask.expense ProbComp.boolDistAdvantage residual loss
  rw [Projection.average, Projection.average]
  refine (abs_abs_sub_abs_le _ _).trans ?_
  simp only [original, Finset.expect_sub_distrib, sub_sub_sub_cancel_left]
  rw [← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le_expect fun B _ ↦ ?_)
  have he {ι : Type} [Fintype ι] [Nonempty ι] (f : ι → ℝ) (c : ℝ) :
      (𝔼 s, f s) - c = 𝔼 s, (f s - c) := by
    rw [Finset.expect_sub_distrib, Finset.expect_const Finset.univ_nonempty]
  rw [he]
  exact Finset.abs_expect_le _ _

theorem negligible_loss {P : Polynomial ℕ} (hl : HardAt samples) (hd : Small O P)
    (p : Polynomial ℕ) (t : ∀ j, Menu j (p.eval j)) :
    negligible (fun j ↦ ENNReal.ofReal (loss O j (t j))) := by
  choose f hf hb using fun j ↦ simultaneous O j hd
  let ε := fun j ↦ IntervalCover.Circuit.expense samples j (f j)
  have hn : negligible (fun j ↦ ENNReal.ofReal (ε j)) := hl (budget P) f hf
  have h2 := negligible_ofReal_add hn hn
  have h4 := negligible_ofReal_add h2 h2
  have hm := negligible_polynomial_mul h4 p
  simp only [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hm
  have ha := negligible_ofReal_add hm h4
  apply Tangent.Joint.decay
  refine negligible_of_le ?_ (negligible_ofReal_add ha ha)
  intro j
  have h := loss_sq O j (t j) (hb j)
  apply ENNReal.ofReal_le_ofReal
  unfold ε
  linarith

theorem circular_iff_residual {P : Polynomial ℕ} (hl : HardAt samples) (hd : Small O P)
    (p : Polynomial ℕ) (t : ∀ j, Menu j (p.eval j)) :
    negligible (fun j ↦ ENNReal.ofReal (advantage (native j) (dimension j)
      (publicSamples j) (fresh j) (O j))) ↔
    negligible (fun j ↦ ENNReal.ofReal (residual O j (t j))) := by
  rw [circular_iff_free O (Gates.zero O hl hd)]
  have h := negligible_loss O hl hd p t
  constructor
  · intro hf
    refine negligible_of_le ?_ (negligible_ofReal_add hf h)
    intro j
    exact ENNReal.ofReal_le_ofReal (by linarith [abs_le.mp (compare O j (t j))])
  · intro hg
    refine negligible_of_le ?_ (negligible_ofReal_add hg h)
    intro j
    exact ENNReal.ofReal_le_ofReal (by linarith [abs_le.mp (compare O j (t j))])

end FormalProof4FHE.LWE.GSWOneCircular.Triangle.FreeMask.Extract.HighRow.ListShift
