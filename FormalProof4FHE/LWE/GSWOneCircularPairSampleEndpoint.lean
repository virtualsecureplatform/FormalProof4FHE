import FormalProof4FHE.LWE.GSWOneCircularPairSampleGame

/-! # A single equation for the two internal bits -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.PairSample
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
open Recycle (encode)
open NativeResize (merge)
open NativeTriangle (low down split_table split_masks down_real down_merge place move
  compiled_bound translate low_signal low_small)
open DigitOffset (trial movementCost)

/-! ## One column at the native modulus supplies the required entropy -/

section

open Tangent.Clique.Direct.Flip.Original (size size_eq)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open NativeTriangle (cap flood compiler_error split_large baseline)
variable (k : ℕ)
local notation "N" => dimension k
local notation "κ" => scale k
local notation "W" => width k
local notation "q" => modulus k
local notation "a" => cutoff k
local notation "B" => narrowPrecision k
local notation "ok" => atRoot k ≤ k
local notation "v" => 2^(scale k + atRoot k)
local notation "z" => 2^(8*scale k)
local notation "w" => 8*scale k + (scale k + atRoot k)
local notation "p" => 2^(8*scale k + (scale k + atRoot k))
local notation "h" => 2^(width k - (8*scale k + (scale k + atRoot k)))

theorem two : 2 ≤ N := by
  rw [dim_formula]
  exact Nat.le_mul_of_pos_right _ (by positivity)

def split : Fin 2 ⊕ Fin (dimension k - 2) ≃ Fin (dimension k) :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le (two k)))

theorem room (hk : ok) (hn : 11 ≤ k) : w ≤ a ∧ w ≤ W := by
  have hx : 12*κ ≤ W := by
    change 12*κ ≤ κ^2
    rw [sq]
    exact Nat.mul_le_mul_right _ (by unfold scale; omega)
  change w ≤ W-2*κ ∧ w ≤ W
  unfold scale at *
  omega

theorem split_input (hk : ok) (hn : 11 ≤ k) : q = p*h := by
  rw [show q = 2^W by unfold modulus; rfl,← pow_add,Nat.add_sub_of_le (room k hk hn).2]

theorem narrow_eventually : ∀ᶠ i in atTop, narrowPrecision i ≤ 2^i := by
  filter_upwards [eventually_polynomial_lt ((Polynomial.X+1)^4)] with i hi
  simpa [narrowPrecision,scale] using hi.le

theorem scales (hk : ok) (hn : 11 ≤ k) (he : B ≤ 2^k) (j : Fin (native k).levels) :
    2^(j.val-a) * B ≤ 2^a := by
  have hx := (room k hk hn).1
  have hj : j.val < W := j.isLt
  refine (Nat.mul_le_mul_left _ he).trans ?_
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  change w ≤ W-2*κ at hx
  change j.val-(W-2*κ)+k ≤ W-2*κ
  unfold scale at *
  omega

theorem margin (hk : ok) : v^(2+1) * 2^(2*k) ≤ z := by
  rw [← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold scale; omega)

end

/-! ## Statistical cost of the one-column conversion -/

section

open Tangent.Clique.Direct.Flip.Original (size size_eq)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open NativeTriangle (cap flood compiler_error split_large baseline)
variable (k : ℕ)
local notation "idx" => atRoot k
local notation "N" => dimension k
local notation "M" => count k
local notation "κ" => scale k
local notation "a" => cutoff k
local notation "B" => narrowPrecision k
local notation "rad" => wideRadius k
local notation "retry" => retries k
local notation "ok" => atRoot k ≤ k
local notation "v" => 2^(scale k + atRoot k)
local notation "u" => 2^(width k - (scale k + atRoot k))
local notation "z" => 2^(8*scale k)

local notation "C_T" => DigitMix.cost (2^(8*scale k)) 1 (count k)
local notation "sizeVec" => Fintype.card (Recycle.Vec (2^(scale k+atRoot k)) 2)
local notation "sizeCol" => Fintype.card (Recycle.Col (2^(scale k+atRoot k)) 2)
local notation "step" => movementCost 2 1 (2^(width k - (scale k + atRoot k))) (narrowPrecision k)
local notation "rate" => (count k : ℝ) * (1/2:ℝ)^(atRoot k)

theorem cap_bound (hk : ok) : step ≤ cap.eval k * u := by
  have h₀ : 2 ≤ k := by unfold atRoot at hk; omega
  have h₁ : 9 ≤ N := by
    rw [dim_formula]
    exact (show 9 ≤ 2*3^5 by decide).trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (by omega) _))
  rw [show step = (1+1*B+8)*u by unfold movementCost DigitOffset.bound NativeResize.movement; ring]
  simp only [NativeTriangle.cap,Polynomial.eval_add,Polynomial.eval_pow,Polynomial.eval_mul,
    Polynomial.eval_X,Polynomial.eval_one,size_eq]
  have ht : 1 ≤ N^2 := Nat.one_le_pow _ _ (by omega)
  change (1+1*(k+1)^4+8)*u ≤ _
  gcongr
  omega

theorem rates (hk : ok) : C_T sizeCol ≤ rate ∧ C_T sizeVec ≤ rate := by
  have hh (x : ℕ) (hx : x ≤ v^(2+1)) : C_T x ≤ rate := by
    rw [DigitMix.cost,pow_one,Nat.cast_pow,Nat.cast_ofNat]
    exact (Triangle.hash_bound_of_margin k (8*κ) x
      ((Nat.mul_le_mul_right _ hx).trans (margin k hk))).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk)
        (Nat.cast_nonneg _))
  constructor
  · apply hh
    rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,ZMod.card,← pow_succ]
  apply hh
  rw [Fintype.card_fun,Fintype.card_fin,ZMod.card]
  exact Nat.pow_le_pow_right (by positivity) (Nat.le_succ _)

noncomputable def cost := realCost z v u 2 M rad retry B a + C_T sizeCol

theorem cost_le (hk : ok) :
    cost k ≤ (M:ℝ) * (2*((cap.eval k:ℕ):ℝ)+6) * (1/2:ℝ)^idx := by
  unfold cost realCost
  rw [Nat.choose_self]
  obtain ⟨hv,hm⟩ := rates k hk
  linarith [flood k hk _ (cap_bound k hk),flood k hk _ (compiler_error k hk)]

theorem cost_small : negligible (fun i ↦ ENNReal.ofReal (cost i)) := by
  have ht := scaled (rowPolynomial * (2*NativeTriangle.cap+6))
    (index_negligible DiscreteGaussianTail.half_pow_negligible)
  refine negligible_of_eventuallyLE ?_ ht
  filter_upwards [smaller] with i hi
  apply ENNReal.ofReal_le_ofReal
  simpa only [Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_ofNat,
    rowPolynomial_eval,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] using cost_le i hi

end

/-! ## The exact remaining comparison on one triangular equation -/

section

open Tangent.Clique.Direct.Flip.Original (size size_eq)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open NativeTriangle (cap flood compiler_error split_large baseline)
variable (k : ℕ)
local notation "N" => dimension k
local notation "κ" => scale k
local notation "a" => cutoff k
local notation "B" => narrowPrecision k
local notation "rad" => wideRadius k
local notation "retry" => retries k
local notation "ok" => atRoot k ≤ k
local notation "r" => scale k + atRoot k
local notation "v" => 2^(scale k + atRoot k)
local notation "u" => 2^(width k - (scale k + atRoot k))
local notation "z" => 2^(8*scale k)
local notation "w" => 8*scale k + (scale k + atRoot k)
local notation "p" => 2^(8*scale k + (scale k + atRoot k))

local notation "g" => native k
local notation "pub" => publicSamples k
local notation "offer" => ViewObserver k

/-- Two mask words and one response. -/
abbrev Table := BatchTranscript (ZMod (modulus k)) 2 1

def source : ProbComp (Table k) := Triangle.source a (narrow k) 2

def observer (D : offer) : Table k → ProbComp Bool :=
  reader (split k) g pub a D u p z v rad retry

noncomputable def difference (F : Table k → ProbComp Bool) :=
  |score (source k) F - score ($ᵗ Table k) F|

theorem finite (hk : ok) (hn : 11 ≤ k) (he : B ≤ 2^k) (D : offer) :
    |advantage g N pub (fresh k) D - difference k (observer k D)| ≤
      cost k + baseline k D := by
  rw [cost,add_assoc]
  exact compare (split k) g pub a D (split_input k hk hn) (pow_add 2 (8*κ) r)
    (j := 8*κ) («w» := w) rfl rfl (split_large k hk)
    (pow_dvd_pow 2 (room k hk hn).1) rfl rad retry B (scales k hk hn he)
    (narrow k) (narrow_support_bound k)

theorem small_difference (hl : Hard dimension) (P₀ : Polynomial ℕ)
    (D : ∀ i, ViewObserver i) (hd : Small D P₀) :
    negligible (fun i ↦ ENNReal.ofReal
      |advantage (native i) (dimension i) (publicSamples i) (fresh i) (D i) -
        difference i (observer i (D i))|) := by
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add cost_small
    (NativeFlip.zero_to_ideal hl P₀ D hd))
  filter_upwards [smaller,eventually_ge_atTop 11,narrow_eventually] with i hi hn hi'
  exact ENNReal.ofReal_le_ofReal (finite i hi hn hi' _)

/-- Equivalence for the specific observer obtained by using the table
twice and then filling in the exterior of the secret. -/
theorem circular_iff (hl : Hard dimension) : Circular ↔
    ∀ (P₀ : Polynomial ℕ) (D : ∀ i, ViewObserver i), Small D P₀ →
      negligible (fun i ↦ ENNReal.ofReal (difference i (observer i (D i)))) := by
  constructor
  · intro hc P₀ D hd
    refine negligible_of_le ?_ (negligible_ofReal_add (hc P₀ D hd)
      (small_difference hl P₀ D hd))
    intro i
    apply ENNReal.ofReal_le_ofReal
    apply sub_le_iff_le_add'.mp
    rw [abs_sub_comm]
    exact le_abs_self _
  intro hc P₀ D hd
  refine negligible_of_le ?_ (negligible_ofReal_add (hc P₀ D hd)
    (small_difference hl P₀ D hd))
  intro i
  exact ENNReal.ofReal_le_ofReal (sub_le_iff_le_add'.mp (le_abs_self _))

end

end FormalProof4FHE.LWE.GSWOneCircular.PairSample
