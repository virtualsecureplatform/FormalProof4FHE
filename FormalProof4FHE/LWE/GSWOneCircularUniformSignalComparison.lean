import FormalProof4FHE.LWE.GSWOneCircularUniformSignalRow

/-! # Mean disagreement with a uniform query at square root modulus -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.UniformSignal
open OracleComp Matrix Filter Finset
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open StoredParity.Circuit.Correction.Worst.Padding
open TFHE.NoiseBounds
open FreeSet (aux rounds)
open RefreshStep (value)
open PublicRefresh (row)
open BoundedMoment
open RandomPhase (top)

open CoarseQuery (inflate shrink)

open RoundingTail (adjust push total)

/-! ## Each mismatch occurs at an endpoint or on the rounding tail -/

section

variable (k : ℕ)
local notation "Ks" => Bits (aux k)
local notation "d" => aux k
local notation "p" => modulus (FreeSet.index k)
local notation "R" => ZMod (modulus (FreeSet.index k))
local notation "Row" => (Fin (aux k) → ZMod (modulus (FreeSet.index k))) × ZMod (modulus (FreeSet.index k))
local notation "E" => WideCenter.radius k
local notation "mag" => LatticeCrypto.centeredRepr

variable {v : ℕ} [NeZero v]

variable {l : ℕ}

variable {u : ℕ} [NeZero u]
local notation "A₀" => Fin (aux k) → ZMod (modulus (FreeSet.index k))
variable {m : ℕ}
local notation "spin" => Fin (modulus (FreeSet.index k)/2)
local notation "gap₀" => (modulus (FreeSet.index k)/128)

structure Fits (u v m : ℕ) : Prop where
  exact : p = u*v
  scale : v = 64*m
  range : 2*u+d ≤ m*u
  size : 16*d ≤ m^2
  positive : 0 < d
  divides : p = 128*gap₀
  room : E ≤ gap₀

omit [NeZero v] [NeZero u] in
theorem center (h : Fits k u v m) (b : Bool) (r : spin) (x : R)
    (hl : 3*gap₀ ≤ r.val) (hr : 3*gap₀ ≤ r.rev.val)
    (he : (mag (x - rotation b r)).natAbs ≤ 3*gap₀) :
    top x = b := by
  have hp := h.divides
  have ht := r.isLt
  rw [Fin.val_rev] at hr
  let e := mag (x - rotation b r)
  have hx : x = ((rotation b r).val:R)+(e:R) := by
    rw [ZMod.natCast_zmod_val,show (e:R) = x - rotation b r from
      (LatticeCrypto.centeredRepr_intCast _).symm]
    abel
  change e.natAbs ≤ _ at he
  have hu := rotated (by omega : p = 2*(p/2)) b r
  have ho := NandDecrypt.lift_val k x _ e hx (by split at hu <;> omega)
    (by split at hu <;> omega)
  cases b <;> simp [top] at hu ⊢ <;> omega

def ask (u v : ℕ) (Y : Row) : (Fin (aux k) → ZMod v) × ZMod v :=
  shrink u v (adjust u Y)

theorem same (h : Fits k u v m) (s : Ks) (Y : Row) (hy : (mag (value s Y)).natAbs ≤ E)
    (a : A₀) (b : Bool) (r : spin) (hl : 3*gap₀ ≤ r.val) (hr : 3*gap₀ ≤ r.rev.val)
    (ha : (total u s (push u (Y.1+a))).natAbs ≤ m*u) :
    top (value s (ask k u v (mix k s Y a (rotation b r)))) = b := by
  let X := mix k s Y a (rotation b r)
  let Z := inflate h.exact (ask k u v X)
  have hh : value s X = value s Y + rotation b r := by
    simp only [value,X,mix,dotProduct_add]
    abel
  have hv := h.scale
  have he : m*u = 2*gap₀ := by
    have : p = 64*(m*u) := by rw [h.exact,hv]; ring
    have := h.divides
    omega
  rw [← CoarseQuery.same h.exact (by omega),← CoarseQuery.inflated h.exact]
  refine center k h b r (value s Z) hl hr ?_
  have hi : value s Z - rotation b r = value s Y - (value s X - value s Z) := by
    rw [hh]
    abel
  rw [hi]
  refine (centeredRepr_sub_natAbs_le _ _).trans ?_
  exact (Nat.add_le_add hy (RoundingTail.bound h.exact h.range s X ha)).trans
    (by have := h.room; omega)

def miss (b g : Bool) : ℝ := if g = b then 0 else 1

theorem point (h : Fits k u v m) (s : Ks) (Y : Row) (hy : (mag (value s Y)).natAbs ≤ E)
    (a : A₀) (b : Bool) (r : spin) :
    miss b (top (value s (ask k u v (mix k s Y a (rotation b r))))) ≤
      RoundingTail.bad u m s (push u (Y.1+a)) + edge r := by
  by_cases ha : (total u s (push u (Y.1+a))).natAbs ≤ m*u
  · rw [RoundingTail.bad,ite_eq_left ha,zero_add]
    by_cases hl : 3*gap₀ ≤ r.val
    · by_cases hr : 3*gap₀ ≤ r.rev.val
      · rw [same k h s Y hy a b r hl hr ha]
        simp only [miss,edge,left,not_lt.mpr hl,not_lt.mpr hr,↓reduceIte,zero_add,le_refl]
      simp only [miss,edge,left,ite_eq_right (not_lt.mpr hl),ite_eq_left (not_le.mp hr)]
      split <;> norm_num
    simp only [miss,edge,left,ite_eq_left (not_le.mp hl)]
    split_ifs <;> norm_num
  rw [RoundingTail.bad,ite_eq_right ha]
  unfold miss edge left
  split_ifs <;> norm_num

end

/-! ## Uniform query law and a constant probability of a label mismatch -/

section

variable (k : ℕ)
local notation "Ks" => Bits (aux k)
local notation "d" => aux k
local notation "p" => modulus (FreeSet.index k)
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "R" => ZMod (modulus (FreeSet.index k))

variable {v : ℕ} [NeZero v]
local notation "SmallRow" => (Fin (aux k) → ZMod v) × ZMod v

variable {l : ℕ}

variable {u : ℕ} [NeZero u]
local notation "A₀" => Fin (aux k) → ZMod (modulus (FreeSet.index k))
variable {m : ℕ}
local notation "fresh" s:arg => Tangent.Twin.fixed
  (UniformInterval.draw (modulus (FreeSet.index k)) (WideCenter.radius k)) (Nat.choose (aux k) 2) s
local notation "spin" => Fin (modulus (FreeSet.index k)/2)
local notation "Item" => Bits (aux k) → IntervalTriangle.Table k → Bool →
  ((Fin (aux k) → ZMod v) × ZMod v) → ℝ
local notation "TestQ" => Bits (aux k) → IntervalTriangle.Table k →
  ((Fin (aux k) → ZMod v) × ZMod v) → ℝ

omit [NeZero v] in
theorem tail (h : Fits k u v m) (s : Ks) (a : A₀) :
    (𝔼 y, RoundingTail.bad u m s (push u (a+y))) ≤ 1/128 := by
  have hh : (𝔼 y, RoundingTail.bad u m s (push u (a+y))) =
      𝔼 y : A₀, RoundingTail.bad u m s y := by
    refine Fintype.expect_equiv ((Equiv.addLeft a).trans
      (Equiv.addRight (fun _ ↦ (↑(u/2:ℕ):R)))) _ _ fun _ ↦ rfl
  rw [hh]
  have hx : (8:ℝ) ≤ (m:ℝ)^2/(2*d) := by
    have hd := h.positive
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast (show 8*(2*d) ≤ m^2 by linarith only [h.size])
  refine (RoundingTail.tail u ⟨v,h.exact⟩ h.positive m s).trans ?_
  have he := (Real.exp_le_exp.mpr (neg_le_neg hx))
  have hs := CountTails.power_bound 8
  norm_num at hs
  linarith only [he,hs]

noncomputable def observe (F : TestQ) :=
  𝔼 s : Ks, expectation (fresh s) fun X ↦ 𝔼 Z, F s X Z

noncomputable def joint (u : ℕ) (c : Col) (F : Item) :=
  𝔼 s : Ks, expectation (fresh s) fun X ↦ 𝔼 a : A₀, 𝔼 b : Bool, 𝔼 r : spin,
    F s X b (ask k u v (mix k s (row k c X) a (rotation b r)))

theorem marginal (h : Fits k u v m) (c : Col) (F : TestQ) :
    joint k u c (fun s X _ Z ↦ F s X Z) = observe k F := by
  unfold joint observe
  refine expect_congr rfl fun s _ ↦ congrArg (expectation (fresh s)) (funext fun X ↦ ?_)
  have hp : p = 2*(p/2) := by have := h.divides; omega
  rw [uniform k hp s (row k c X) (fun Y ↦ F s X (ask k u v Y))]
  exact RoundingTail.uniform h.exact (F s X)

theorem mismatch (h : Fits k u v m) (c : Col) :
    joint k u c (fun s _ b (Z : SmallRow) ↦ miss b (top (value s Z))) ≤ 1/8 := by
  have hp := h.divides
  have hp₀ : 0 < p := NeZero.pos _
  let : NeZero (p/2) := ⟨by omega⟩
  unfold joint
  conv_rhs => rw [← expect_const (ι := Ks) univ_nonempty (1/8:ℝ)]
  refine expect_le_expect fun s _ ↦ ?_
  conv_rhs => rw [← expectation_const (fresh s) (1/8:ℝ)]
  refine AverageRefresh.integrate _ fun X hx ↦ ?_
  refine le_trans (expect_le_expect fun a _ ↦ expect_le_expect fun b _ ↦
    expect_le_expect fun r _ ↦ point k h s _ (phase k s c hx) a b r) ?_
  simp only [expect_add_distrib,expect_const univ_nonempty]
  linarith only [tail k h s (row k c X).1,edge_mean hp]

end

/-! ## One power of two of order the square root of the dimension -/

section

variable (k : ℕ)
local notation "d" => aux k
local notation "w" => width (FreeSet.index k)
local notation "p" => modulus (FreeSet.index k)

variable {v : ℕ} [NeZero v]

variable {l : ℕ}

variable {u : ℕ} [NeZero u]

variable {m : ℕ}

def size := aux k
def half := Nat.log 2 (size k)/2
def sample := 8 * 2^(half k)
def bits := min (half k+9) w

theorem joins : w = w-bits k+bits k :=
  (Nat.sub_add_cancel (min_le_right _ w)).symm

theorem split : p = 2^(w-bits k)*2^(bits k) := by
  rw [← pow_add,← joins]
  unfold modulus
  rfl

theorem square (hd : 0 < d) :
    16*d ≤ (sample k)^2 ∧ (sample k)^2 ≤ 64*size k := by
  have hp : 0 < size k := hd
  have hh : (sample k)^2 = 64 * (2^(2*half k)) := by
    rw [sample,mul_pow,← pow_mul,mul_comm (half k),show (8:ℕ)^2=64 by decide]
  have hu : 2 * half k ≤ Nat.log 2 (size k) := by unfold half; omega
  have hl : Nat.log 2 (size k)+1 ≤ 2*half k+2 := by unfold half; omega
  have hx := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (size k)).trans_le
    (Nat.pow_le_pow_right (by decide) hl)
  rw [pow_add] at hx
  rw [hh]
  refine ⟨?_,Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right (by decide) hu).trans
    (Nat.pow_log_le_self 2 hp.ne'))⟩
  change 16 * size k ≤ _
  omega

theorem enough (hr : 16 ≤ rounds k) : bits k = half k+9 ∧ d ≤ 2^(w-bits k) := by
  obtain ⟨hd,hb⟩ := GateGrowth.dimension_bound k hr
  have hs : 0 < size k := by unfold size; positivity
  have ht : size k < 2^(2*rounds k) := hb
  have h₁ : half k < rounds k := by
    have := Nat.log_lt_of_lt_pow hs.ne' ht
    unfold half
    omega
  have hw : 65536*rounds k ≤ w :=
    (Nat.mul_le_mul_right _ (GateGrowth.span_large k hr).1).trans (FreeSet.below k)
  have he : bits k = half k+9 := min_eq_left (by omega)
  exact ⟨he,hb.le.trans (Nat.pow_le_pow_right (by decide) (by omega))⟩

theorem modulus_bound (hr : 16 ≤ rounds k) :
    256^2*d ≤ (2^(bits k))^2 ∧ (2^(bits k))^2 ≤ 512^2*d := by
  obtain ⟨he,_⟩ := enough k hr
  have hp : 2^(bits k) = 64*sample k := by rw [he,pow_add,sample]; ring
  obtain ⟨hm,hb⟩ := square k (GateGrowth.dimension_bound k hr).1
  change (sample k)^2 ≤ 64*d at hb
  rw [hp,mul_pow]
  constructor <;> omega

theorem fits (hr : 16 ≤ rounds k) :
    Fits k (2^(w-bits k)) (2^(bits k)) (sample k) := by
  obtain ⟨he,hd⟩ := enough k hr
  have hp : 2^(bits k) = 64*sample k := by rw [he,pow_add,sample]; ring
  have hh := (GateGrowth.dimension_bound k hr).1
  have hw : 65536*rounds k ≤ w :=
    (Nat.mul_le_mul_right _ (GateGrowth.span_large k hr).1).trans (FreeSet.below k)
  have hv : p = 128*2^(w-7) := by
    rw [show (128:ℕ) = 2^7 by decide,← pow_add,show 7+(w-7)=w by omega]
    unfold modulus
    rfl
  refine ⟨split k,hp,?_,(square k hh).1,hh,by omega,?_⟩
  · have hs : 3 ≤ sample k := by
      unfold sample
      have hi : 0 < 2^(half k) := by positivity
      omega
    exact le_trans (by omega) (Nat.mul_le_mul_right _ hs)
  rw [hv,Nat.mul_div_cancel_left _ (by decide)]
  exact Nat.pow_le_pow_right (by decide) (by omega : w/3/3 ≤ w-7)

end

end FormalProof4FHE.LWE.GSWOneCircular.UniformSignal
