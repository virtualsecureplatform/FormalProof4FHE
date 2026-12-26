import FormalProof4FHE.LWE.GSWOneCircularNativeTriangleGame

/-! # A triangular decision game down to a linear dimension -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeTriangle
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

open NativeBias (uniform_average iid_average)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open TFHE.NoiseBounds
open Mini.Remix (atRoot smaller square_bound poly_mono index_negligible)
open HelperEntropy (padding modulus_split high)
open LeftoverHash (binarySubsetSum)
open Recycle (rows encode mix recycle pack)
open NativeResize (merge liftTest loadBatch ready)

/-! ## One row per pair at a smaller modulus -/

section

open Tangent.Clique.Direct.Flip.Original (size size_eq)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
variable (k : ℕ)
local notation "idx" => atRoot k
local notation "N" => dimension k
local notation "κ" => scale k
local notation "W" => width k
local notation "w" => width (atRoot k)
local notation "p" => modulus (atRoot k)
local notation "q" => modulus k
local notation "a" => cutoff k
local notation "l" => padding k
local notation "B" => narrowPrecision (atRoot k)
local notation "ok" => atRoot k ≤ k
local notation "r" => scale k + atRoot k
local notation "b" => width (atRoot k) - 2*scale k
local notation "v" => 2^(scale k + atRoot k)
local notation "u" => 2^(width k - (scale k + atRoot k))
local notation "h" => 2^(width (atRoot k) - (scale k + atRoot k))

def bits := r

/-- The cap makes the layout total even at the smallest parameter. -/
def dim := min N (2 * bits k + 4)

/-- Any block size from the linear entropy threshold up to the full secret. -/
structure DimFamily where
  len : ℕ → ℕ
  upper : ∀ i, len i ≤ dimension i
  lower : ∀ i, atRoot i ≤ i → dim i ≤ len i

def linear : DimFamily := ⟨dim,fun _ ↦ min_le_left _ _,fun _ _ ↦ le_rfl⟩

def split (m : DimFamily) (i : ℕ) : Fin (m.len i) ⊕ Fin (dimension i - m.len i) ≃
    Fin (dimension i) :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le (m.upper i)))

theorem dim_eq (hk : ok) : dim k = 2*r + 4 := by
  have hh : 2 ≤ k := by unfold atRoot at hk; omega
  rw [dim,bits,min_eq_right]
  rw [dim_formula]
  have hi := Nat.mul_le_mul_right (k+1) (Nat.pow_le_pow_left (show 3 ≤ k+1 by omega) 4)
  unfold scale
  nlinarith

theorem bits_fit (hk : ok) : r ≤ b ∧ b ≤ w ∧ w ≤ W := by
  have hv : 4*κ + idx ≤ w := by
    unfold width scale
    nlinarith [square_bound k]
  have h₀ : idx ≤ κ := le_trans hk (Nat.le_succ _)
  exact ⟨by omega,Nat.sub_le _ _,Nat.pow_le_pow_left (Nat.succ_le_succ hk) _⟩

theorem split_low (hk : ok) : p = v*h := by
  have ⟨h₀,h₁,_⟩ := bits_fit k hk
  rw [show p = 2^w by unfold modulus; rfl]
  rw [← pow_add,Nat.add_sub_of_le (h₀.trans h₁)]

theorem split_large (hk : ok) : q = u*v := by
  have ⟨h₀,h₁,h₂⟩ := bits_fit k hk
  rw [show q = 2^W by unfold modulus; rfl]
  rw [← pow_add,Nat.sub_add_cancel (h₀.trans (h₁.trans h₂))]

theorem scale_power (hk : ok) : 2^a = l*2^b := by
  have hw := (bits_fit k hk).2.2
  have hv : 4*κ + idx ≤ w := by
    unfold width scale
    nlinarith [square_bound k]
  change 2^(W-2*κ) = 2^(W-w)*2^b
  rw [← pow_add,show W-w+b = W-2*κ by omega]

theorem narrow_eventually : ∀ᶠ i in atTop, narrowPrecision (atRoot i) ≤ 2^(atRoot i) := by
  have hh := Mini.Remix.grows.eventually (eventually_polynomial_lt ((Polynomial.X+1)^4))
  filter_upwards [hh] with i hi
  simpa [narrowPrecision,scale] using hi.le

theorem scales (hk : ok) (he : B ≤ 2^idx) (j : Fin (native k).levels) :
    2^(j.val-a) * (l*B) ≤ 2^a := by
  have hw := (bits_fit k hk).2.2
  have hv : 4*κ + idx ≤ w := by
    unfold width scale
    nlinarith [square_bound k]
  have hj : j.val < W := j.isLt
  change 2^(j.val-(W-2*κ)) * (2^(W-w)*B) ≤ 2^(W-2*κ)
  refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ he)).trans ?_
  rw [← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem margin (hk : ok) : v^(dim k + 1) * 2^(2*k) ≤ 2^((dim k).choose 2) := by
  rw [dim_eq k hk,Nat.choose_two_right,show 2*r+4 = (r+2)*2 by omega,
    mul_right_comm (r+2) 2, Nat.mul_div_cancel _ (by decide),← pow_mul,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  rw [show (r+2)*2-1 = 2*r+3 by omega]
  unfold scale
  nlinarith

theorem larger_margin (hk : ok) {x : ℕ} (hx : dim k ≤ x) :
    v^(x+1) * 2^(2*k) ≤ 2^(x.choose 2) := by
  induction x, hx using Nat.le_induction with
  | base => exact margin k hk
  | succ x hx ih =>
    have h₀ : v ≤ 2^x := by
      rw [dim_eq k hk] at hx
      exact Nat.pow_le_pow_right (by decide) (by omega)
    conv_rhs => rw [Nat.choose_succ_succ, Nat.choose_one_right, pow_add, mul_comm]
    rw [pow_succ v (x+1), mul_right_comm]
    exact Nat.mul_le_mul ih h₀

end

/-! ## Negligible expansion and noise losses at every admissible dimension -/

section

open Tangent.Clique.Direct.Flip.Original (size size_eq)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
variable (m : DimFamily) (k : ℕ)
local notation "idx" => atRoot k
local notation "N" => dimension k
local notation "M" => count k
local notation "κ" => scale k
local notation "W" => width k
local notation "q" => modulus k
local notation "a" => cutoff k
local notation "B" => narrowPrecision (atRoot k)
local notation "rad" => wideRadius k
local notation "retry" => retries k
local notation "ok" => atRoot k ≤ k
local notation "r" => scale k + atRoot k
local notation "v" => 2^(scale k + atRoot k)
local notation "u" => 2^(width k - (scale k + atRoot k))
local notation "d" => m.len k
local notation "T" => Nat.choose (m.len k) 2
local notation "C_T" => Recycle.cost (Nat.choose (m.len k) 2) (count k)
local notation "loss" => Reduction.loss (count k) (wideRadius k) (retries k)
local notation "sizeVec" => Fintype.card (Recycle.Vec (2^(scale k+atRoot k)) (m.len k))
local notation "sizeCol" => Fintype.card (Recycle.Col (2^(scale k+atRoot k)) (m.len k))
local notation "step" => NativeResize.movement (m.len k) (Nat.choose (m.len k) 2)
  (2^(width k - (scale k + atRoot k))) (narrowPrecision (atRoot k))
local notation "rate" => (count k : ℝ) * (1/2:ℝ)^(atRoot k)

noncomputable def cap : Polynomial ℕ := 1 + size^2 * (Polynomial.X+1)^4 + size

theorem cap_bound (hk : ok) : step ≤ cap.eval k * u := by
  have hd : d ≤ N := m.upper k
  have ht : T ≤ N^2 := (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left hd _)
  have he : B ≤ (k+1)^4 := Nat.pow_le_pow_left (Nat.succ_le_succ hk) _
  rw [show step = (1+T*B+d)*u by unfold NativeResize.movement; ring]
  simp only [cap,Polynomial.eval_add,Polynomial.eval_pow,Polynomial.eval_mul,Polynomial.eval_X,
    Polynomial.eval_one,size_eq]
  gcongr

theorem wide (hk : ok) : u * 2^idx ≤ 2*rad + 1 := by
  have ⟨h₀,h₁,h₂⟩ := bits_fit k hk
  have hx : r ≤ W := h₀.trans (h₁.trans h₂)
  have hv : 1 ≤ k := by unfold atRoot at hk; omega
  have hh : 2^κ * (u * 2^idx) = 2^κ * rad := by
    rw [radius_eq k hv,show q = 2^W by unfold modulus; rfl,← pow_add,← pow_add,
      show κ + (W-r+idx) = W by omega]
  have := Nat.eq_of_mul_eq_mul_left (show 0 < 2^κ by positivity) hh
  omega

theorem flood (hk : ok) (x : ℕ) (hx : x ≤ cap.eval k * u) :
    loss x ≤ (M:ℝ) * (((cap.eval k:ℕ):ℝ) + 2) * (1/2:ℝ)^idx := by
  have hh : (x:ℝ) / (2*rad+1) ≤ ((cap.eval k:ℕ):ℝ) * (1/2:ℝ)^idx := by
    rw [div_pow,one_pow,mul_one_div,div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast (Nat.mul_le_mul_right (2^idx) hx).trans
      (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (wide k hk))
  have ht := (retry_error_le_half_pow k).trans (pow_le_pow_of_le_one (by norm_num)
    (by norm_num) hk)
  unfold Reduction.loss
  rw [mul_assoc (M:ℝ)]
  exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)

theorem compiler_error (hk : ok) : 2^a ≤ cap.eval k * u := by
  have hv : 1 ≤ cap.eval k := by
    simp only [cap,Polynomial.eval_add,Polynomial.eval_one]
    omega
  have h₀ : idx ≤ κ := le_trans hk (Nat.le_succ _)
  exact (Nat.pow_le_pow_right (by decide)
    (show W - 2*κ ≤ W-r by omega)).trans (Nat.le_mul_of_pos_left _ hv)

theorem rates (hk : ok) : C_T sizeCol ≤ rate ∧ C_T sizeVec ≤ rate := by
  have hh (x : ℕ) (hx : x ≤ v^(d+1)) : C_T x ≤ rate :=
    (Triangle.hash_bound_of_margin k T x
      ((Nat.mul_le_mul_right _ hx).trans (larger_margin k hk (m.lower k hk)))).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk)
        (Nat.cast_nonneg _))
  constructor
  · apply hh
    rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,ZMod.card,pow_succ]
  apply hh
  rw [Fintype.card_fun,Fintype.card_fin,ZMod.card]
  exact Nat.pow_le_pow_right (by positivity) (Nat.le_succ _)

noncomputable def cost := realCost v u d M rad retry B a + C_T sizeCol

theorem cost_le (hk : ok) :
    cost m k ≤ (M:ℝ) * (2*((cap.eval k:ℕ):ℝ)+6) * (1/2:ℝ)^idx := by
  unfold cost realCost
  obtain ⟨hv,hm⟩ := rates m k hk
  linarith [flood k hk _ (cap_bound m k hk),flood k hk _ (compiler_error k hk)]

theorem cost_small : negligible (fun i ↦ ENNReal.ofReal (cost m i)) := by
  have ht := scaled (rowPolynomial * (2*cap+6))
    (index_negligible DiscreteGaussianTail.half_pow_negligible)
  refine negligible_of_eventuallyLE ?_ ht
  filter_upwards [smaller] with i hi
  apply ENNReal.ofReal_le_ofReal
  simpa only [Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_ofNat,
    rowPolynomial_eval,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] using cost_le m i hi

end

/-! ## A smaller decision game for the original fresh GSW key -/

section

open Tangent.Clique.Direct.Flip.Original (size size_eq)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
variable (m : DimFamily) (k : ℕ)
local notation "idx" => atRoot k
local notation "N" => dimension k
local notation "a" => cutoff k
local notation "l" => padding k
local notation "B" => narrowPrecision (atRoot k)
local notation "g" => native k
local notation "pub" => publicSamples k
local notation "rad" => wideRadius k
local notation "retry" => retries k
local notation "offer" => ViewObserver k
local notation "ok" => atRoot k ≤ k
local notation "b" => width (atRoot k) - 2*scale k
local notation "v" => 2^(scale k + atRoot k)
local notation "u" => 2^(width k - (scale k + atRoot k))
local notation "d" => m.len k
local notation "Tr" => BatchTranscript (ZMod (modulus (atRoot k))) (m.len k) (Nat.choose (m.len k) 2)

abbrev Table := Tr

/-- One narrow equation per unordered pair and no ordinary input samples. -/
def source : ProbComp (Table m k) :=
  Triangle.source b (narrow idx) d

def observer (D : offer) : Table m k → ProbComp Bool :=
  reader (split m k) g pub a D l u v rad retry

noncomputable def difference (F : Table m k → ProbComp Bool) :=
  |score (source m k) F - score ($ᵗ Table m k) F|

noncomputable def baseline (D : offer) :=
  |score (zero g N pub (fresh k)) D - score (GSWOneCircular.ideal g N pub) D|

theorem finite (hk : ok) (he : B ≤ 2^idx) (D : offer) :
    |advantage g N pub (fresh k) D - difference m k (observer m k D)| ≤
      cost m k + baseline k D := by
  rw [cost,add_assoc]
  exact compare (split m k) g pub a D (split_low k hk) (split_large k hk)
    (modulus_split k hk) (scale_power k hk)
    (pow_dvd_pow 2 (bits_fit k hk).1) rfl rad retry B (scales k hk he)
    (narrow idx) (narrow_support_bound idx)

theorem small_difference (hl : Hard dimension) (P₀ : Polynomial ℕ)
    (D : ∀ i, ViewObserver i) (hd : Small D P₀) :
    negligible (fun i ↦ ENNReal.ofReal
      |advantage (native i) (dimension i) (publicSamples i) (fresh i) (D i) -
        difference m i (observer m i (D i))|) := by
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add (cost_small m)
    (NativeFlip.zero_to_ideal hl P₀ D hd))
  filter_upwards [smaller,narrow_eventually] with i hi hi'
  exact ENNReal.ofReal_le_ofReal (finite m i hi hi' _)

/-- Equivalence for the specific observer obtained by using the table
twice and then filling in the exterior of the secret. -/
theorem circular_iff (hl : Hard dimension) : Circular ↔
    ∀ (P₀ : Polynomial ℕ) (D : ∀ i, ViewObserver i), Small D P₀ →
      negligible (fun i ↦ ENNReal.ofReal (difference m i (observer m i (D i)))) := by
  constructor
  · intro hc P₀ D hd
    refine negligible_of_le ?_ (negligible_ofReal_add (hc P₀ D hd)
      (small_difference m hl P₀ D hd))
    intro i
    apply ENNReal.ofReal_le_ofReal
    apply sub_le_iff_le_add'.mp
    rw [abs_sub_comm]
    exact le_abs_self _
  intro hc P₀ D hd
  refine negligible_of_le ?_ (negligible_ofReal_add (hc P₀ D hd)
    (small_difference m hl P₀ D hd))
  intro i
  exact ENNReal.ofReal_le_ofReal (sub_le_iff_le_add'.mp (le_abs_self _))

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeTriangle
