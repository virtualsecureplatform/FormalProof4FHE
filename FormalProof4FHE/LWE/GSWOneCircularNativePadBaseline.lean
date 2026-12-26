import FormalProof4FHE.LWE.GSWOneCircularNativeBlockMoment

/-! # Joint pseudorandomness of the branch without the secret offset -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativePad
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow observe blank)
open Extrapolate (score)

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "a" => depth k

open Mini.Remix.Roll.Wet.Public (Bound)
local notation "Wires" => HelperEntropy.signals k
local notation "fixed" => Tangent.Twin.fixed (narrow k) (count k)
local notation "Check" => HelperEntropy.Observation k → ProbComp Bool
local notation "unif" => ($ᵗ (HelperEntropy.Observation k))

/-- The observer may depend arbitrarily on a small label of the secret.
Use the doubled ordinary sample bound to control all conditional biases. -/
theorem short_label {L : Type} [Fintype L] (z : Ks → L) (F : L → (Check))
    {r : ℕ} (hf : ∀ l, Mixture Wires (F l) r) {δ : ℝ} (h : Bound k r δ) :
    (𝔼 s, |score (fixed s) (F (z s)) - score unif (F (z s))|) ≤
      Real.sqrt ((Fintype.card L:ℝ) * (3*δ)) :=
  NativeBlock.short_label k dimension z F hf h

theorem short_secure (hl : Hard dimension) (P J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
    ∀ i, ∀ (L : Type) [Fintype L], Fintype.card L ≤ J.eval i →
      ∀ (z : Bits (dimension i) → L) (F : L → HelperEntropy.Observation i → ProbComp Bool),
        (∀ l, Mixture (HelperEntropy.signals i) (F l) (P.eval i)) →
        (𝔼 s, |score (Tangent.Twin.fixed (narrow i) (count i) s) (F (z s)) -
          score ($ᵗ (HelperEntropy.Observation i)) (F (z s))|) ≤ ε i :=
  NativeBlock.short_secure dimension hl P J

end

/-! ## A circuit on the auxiliary batch at a fixed linear hint -/

section

variable (k : ℕ)
local notation "M" => count k
local notation "Obs" => HelperEntropy.Observation k
local notation "W" => width k
local notation "q" => modulus k
local notation "Kp" => Bits (length k)
local notation "Vec" => Fin (dimension k) → ZMod (base k)
local notation "Cmat" => Fin (length k) → Fin (dimension k) → ZMod (base k)

local notation "Label" => Bits (dimension k) → Bits (dimension k)

open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open IntervalCover.Circuit.Gates.Decode (queryPoly query_eval)
local notation "Wires" => HelperEntropy.signals k
local notation "fixed" => Tangent.Twin.fixed (narrow k) (count k)
local notation "Check" => HelperEntropy.Observation k → ProbComp Bool
local notation "unif" => ($ᵗ (HelperEntropy.Observation k))

def slice (F : Test k) (C : Cmat) (h : Vec) : Check := fun X ↦ F (X,C,h)

/-- The circuit may be selected separately for each public C and h.
Only its use of the M-column batch is charged. -/
def Fits (F : Test k) (r : ℕ) := ∀ C h, Mixture Wires (slice k F C h) r

def Efficient (F : ∀ i, Test i) (P : Polynomial ℕ) :=
  ∀ i, Fits i (F i) (P.eval i)

def offset (F : Test k) (t : Kp) (C : Cmat) (h : Vec) : Check :=
  fun X ↦ F (X + markBatch k (masked k t),C,h)

theorem add_gates (P : Polynomial ℕ) (F : Check) (hf : Mixture Wires F (P.eval k)) (z : Obs) :
    Mixture Wires (fun X ↦ F (X+z)) ((queryPoly P).eval k) := by
  obtain ⟨I,hI,p,f,hp,ht,hf,he⟩ := hf
  refine ⟨I,hI,p,fun i X ↦ f i (X+z),hp,ht,?_,fun X ↦ he _⟩
  intro i
  have hq : q = 2^W := by unfold modulus; rfl
  have hx : BatchSize Wires W (fun X ↦ X+z) (adder W) := by
    constructor
    · intro u j
      exact (plus hq (Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.input.mask u j)
        (constant (z.1 u j))).budget (by omega)
    intro j
    exact (plus hq (Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.input.body j)
      (constant (z.2 j))).budget (by omega)
  let Z := fun X : Obs ↦ X+z
  have h := (hf i).subst Z
  rw [show pull Z {f i} = {f i ∘ Z} from Set.image_singleton] at h
  rw [query_eval]
  exact ((bundle hx).series h).budget (Nat.le_succ _)

theorem offset_uniform (F : Test k) (t : Kp) (C : Cmat) (h : Vec) :
    score unif (offset k F t C h) = score unif (slice k F C h) := by
  simp only [Extrapolate.score,PartialSearch.event,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  exact Fintype.expect_equiv (Equiv.addRight (markBatch k (masked k t))) _ _ fun _ ↦ rfl

theorem offset_real (F : Test k) (x : Label) :
    score (sample k x) F =
    𝔼 t, 𝔼 C, 𝔼 s, score (fixed s) (offset k F t C (hint k C t (x s))) := by
  simp only [Extrapolate.score,sample,bind_assoc,PartialSearch.event,expectation_pure,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card,
    Tangent.Twin.fixed,offset,input,encode]
  rw [Finset.expect_comm]
  exact Finset.expect_congr rfl fun _ _ ↦ by rw [Finset.expect_comm]

end

/-! ## Uniformity of the linear hint, including a label of the auxiliary string -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "D" => base k
local notation "a" => depth k
local notation "m" => length k
local notation "Kp" => Bits (length k)
local notation "Vec" => Fin (dimension k) → ZMod (base k)
local notation "Cmat" => Fin (length k) → Fin (dimension k) → ZMod (base k)

local notation "fixed" => Tangent.Twin.fixed (narrow k) (count k)
local notation "unif" => ($ᵗ (HelperEntropy.Observation k))

/-- The auxiliary pad stays uniform to a test that also gets an
arbitrary bounded label of t. The offset here is held fixed. -/
theorem uniform_hash {L : Type} [Fintype L] (z : Kp → L)
    (hl : Fintype.card L * 2^((2*scale k)*N + 2*k) ≤ 2^m)
    (F : L → (Cmat) → (Vec) → ℝ) (hf : ∀ l C y, |F l C y| ≤ 1) (x : Ks) :
    |(𝔼 t, 𝔼 C, F (z t) C (hint k C t x)) - 𝔼 t, 𝔼 C, 𝔼 y, F (z t) C y| ≤ (1/2:ℝ)^k := by
  let J := fun l C y ↦ F l C (y + binaryEmbed x)
  have hv : ∀ l C, (𝔼 y, F l C y) = 𝔼 y, J l C y :=
    fun l C ↦ (Fintype.expect_equiv (Equiv.addRight (binaryEmbed x : Vec))
      (J l C) (F l C) (fun _ ↦ rfl)).symm
  simp_rw [hv]
  rw [← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans ?_
  change (𝔼 t, |NativeHints.deviation t (J (z t))|) ≤ _
  have hu := NativeHints.labeled z J (fun l C y ↦ hf l C _)
  apply le_of_sq_le_sq _ (by positivity : 0 ≤ (1/2:ℝ)^k)
  refine hu.trans ?_
  have hc : Fintype.card (Vec) = 2^((2*scale k)*N) := by
    have cv (n d : ℕ) [NeZero d] : Fintype.card (Fin n → ZMod d) = d^n := by
      rw [Fintype.card_fun,Fintype.card_fin,ZMod.card]
    exact (cv N D).trans (pow_mul 2 (2*scale k) N).symm
  rw [hc,div_pow,div_pow,one_pow,one_pow,← pow_mul,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  rw [pow_add,mul_comm 2 k,← mul_assoc] at hl
  exact_mod_cast hl

noncomputable def average (F : Test k) (C : Cmat) (y : Vec) :=
  score unif (slice k F C y)

theorem average_bounded (F : Test k) (C : Cmat) (y : Vec) :
    |average k F C y| ≤ 1 := by
  rw [average,Extrapolate.score,abs_of_nonneg ENNReal.toReal_nonneg]
  apply ENNReal.toReal_le_of_le_ofReal (by norm_num)
  rw [ENNReal.ofReal_one]
  exact probOutput_le_one

theorem avg_prod {X Y : Type} [Fintype X] [Fintype Y] (f : X × Y → ℝ) :
    (𝔼 p, f p) = 𝔼 x, 𝔼 y, f (x,y) := by
  rw [← Finset.univ_product_univ,Finset.expect_product]

theorem uniform_eq (F : Test k) :
    score ($ᵗ Sample k) F = 𝔼 C, 𝔼 y, average k F C y := by
  simp only [average,Extrapolate.score,PartialSearch.event,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card,
    slice]
  rw [avg_prod (X := Obs) (Y := ((Cmat) × (Vec)))]
  simp_rw [avg_prod (X := (Cmat)) (Y := (Vec))]
  rw [Finset.expect_comm]
  exact Finset.expect_congr rfl fun _ _ ↦ by rw [Finset.expect_comm]

end

/-! ## Ordinary binary LWE suffices for the joint baseline -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)

local notation "Label" => Bits (dimension k) → Bits (dimension k)

open NativeBias (uniform_average iid_average)
open IntervalCover.Circuit.Gates.Decode (queryPoly)

/-- The matrix in this intermediate mean is completely uniform. -/
noncomputable def separated (F : Test k) (x : Label) :=
  𝔼 t, 𝔼 C, 𝔼 s, average k F C (hint k C t (x s))

theorem separated_bound (hk : 4 ≤ k) (F : Test k) (x : Label) :
    |separated k F x - score ($ᵗ Sample k) F| ≤ (1/2:ℝ)^k := by
  have hf : separated k F x =
      𝔼 s, 𝔼 t, 𝔼 C, average k F C (hint k C t (x s)) := by
    conv_rhs => rw [Finset.expect_comm]
    exact Finset.expect_congr rfl fun _ _ ↦ by rw [Finset.expect_comm]
  rw [hf,uniform_eq,← Finset.expect_const (ι := Ks) Finset.univ_nonempty
    (𝔼 C, 𝔼 y, average k F C y)]
  refine uniform_average _ _ fun s ↦ ?_
  have h := uniform_hash k (fun _ ↦ ()) (by
    simp only [Fintype.card_unit,one_mul]
    exact Nat.pow_le_pow_right (by decide) (capacity k hk))
    (fun _ ↦ average k F) (fun _ ↦ average_bounded k F) (x s)
  simpa only [Finset.expect_const Finset.univ_nonempty] using h

theorem label_separates (hl : Hard dimension) (P J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
    ∀ i, ∀ (L : Type) [Fintype L], Fintype.card L ≤ J.eval i →
      ∀ (z : Bits (dimension i) → L) (y : L → Bits (dimension i))
        (F : Test i), Fits i F (P.eval i) →
        |score (sample i (y ∘ z)) F - separated i F (y ∘ z)| ≤ ε i := by
  obtain ⟨ε,hε,ht⟩ := short_secure hl (queryPoly P) J
  refine ⟨ε,hε,?_⟩
  intro i L hL hj z y F hf
  rw [offset_real,separated]
  refine uniform_average _ _ fun t ↦ uniform_average _ _ fun C ↦ ?_
  let K := fun l ↦ offset i F t C (hint i C t (y l))
  have hc := ht i L hj z K (fun l ↦ add_gates i P _ (hf C _) (markBatch i (masked i t)))
  simp only [K,offset_uniform] at hc
  rw [← Finset.expect_sub_distrib]
  exact (Finset.abs_expect_le _ _).trans hc

theorem offset_secure (hl : Hard dimension) (P J : Polynomial ℕ) (F : ∀ i, Test i)
    (hf : Efficient F P) (x : ∀ i, Bits (dimension i) → Bits (dimension i))
    (h : ∀ᶠ i in atTop, ∃ (L : Type) (hL : Fintype L), @Fintype.card L hL ≤ J.eval i ∧
      ∃ (z : Bits (dimension i) → L) (y : L → Bits (dimension i)), x i = y ∘ z) :
    negligible (fun i ↦ ENNReal.ofReal
      |score (sample i (x i)) (F i) - score ($ᵗ Sample i) (F i)|) := by
  obtain ⟨ε,hε,ht⟩ := label_separates hl P J
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add hε
    DiscreteGaussianTail.half_pow_negligible)
  filter_upwards [h,eventually_ge_atTop 4] with i hi hk
  obtain ⟨L,hL,hj,z,y,hz⟩ := hi
  apply ENNReal.ofReal_le_ofReal
  rw [hz]
  exact (abs_sub_le _ _ _).trans (add_le_add
    (ht i L hj z y (F i) (hf i)) (separated_bound i hk (F i) _))

theorem ordinary (hl : Hard dimension) (P : Polynomial ℕ) (F : ∀ i, Test i)
    (hf : Efficient F P) :
    negligible (fun i ↦ ENNReal.ofReal
      |score (sample i (plain i)) (F i) - score ($ᵗ Sample i) (F i)|) := by
  apply offset_secure hl P 1 F hf
  exact Eventually.of_forall fun i ↦ ⟨Unit,inferInstance,by simp,fun _ ↦ (),fun _ ↦ blank i,rfl⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.NativePad
