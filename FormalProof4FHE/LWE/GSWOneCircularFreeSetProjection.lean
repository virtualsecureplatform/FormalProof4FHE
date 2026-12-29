import FormalProof4FHE.LWE.GSWOneCircularFreeSetCount

/-! # Controlling all overlaps of keys within a small Hamming ball -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.FreeSet
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open PrecisionGates (Positions Avoids heavy count_heavy)
open PrecisionBudget (span limit)

/-! ## Compressing overlap counts around a fixed secret -/

section

open NativeShort (overlap)
open FreshSphere (flip flip_eq)

section

variable {n m : ℕ}
local notation "Rows" => Finset (Fin n)

def move (A : Rows) : Bits n ≃ Bits n :=
  ⟨fun s ↦ flip s A,fun s ↦ flip s A,
    fun _ ↦ by funext i; by_cases ha : i ∈ A <;> simp [FreshSphere.flip,ha],
    fun _ ↦ by funext i; by_cases ha : i ∈ A <;> simp [FreshSphere.flip,ha]⟩

theorem injective (t : Bits n) {S : Finset (Finset (Fin n))} :
    Function.Injective (fun a : S ↦ flip t a.val) := by
  intro a b h
  exact Subtype.ext ((flip_eq t _).symm.trans ((congrArg (NativeShort.dif t) h).trans (flip_eq t _)))

theorem nearby_overlap (t c : Bits n) (A : Rows) :
    overlap (flip t A) c ≤ overlap t c + A.card := by
  have he : A.card = ∑ i : Fin n, if i ∈ A then (1:ℕ) else 0 := by
    simp
  rw [he,overlap,overlap,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  cases ht : t i <;> cases c i <;> by_cases ha : i ∈ A <;> simp [FreshSphere.flip,ht,ha]

theorem label {d : ℕ} (t : Bits n) (C : Fin d → Bits n)
    {S : Finset (Finset (Fin n))} (hs : ∀ A ∈ S, A.card = m) :
    ∃ (a : S → Fin d → Fin (2*m+1)) (v : (Fin d → Fin (2*m+1)) → Fin d → Fin (n+1)),
      ∀ x, BinaryAux.code C (flip t x.val) = v (a x) := by
  have h₁ (x : S) (j : Fin d) := (nearby_overlap t (C j) x.val).trans
    (Nat.add_le_add_left (hs x.val x.property).le _)
  have h₂ (x : S) (j : Fin d) : overlap t (C j) ≤ overlap (flip t x.val) (C j) + m := by
    have hx := nearby_overlap (flip t x.val) (C j) x.val
    rwa [show flip (flip t x.val) x.val = t from (move x.val).symm_apply_apply t,
      hs _ x.property] at hx
  refine ⟨fun x j ↦ ⟨overlap (flip t x.val) (C j) + m - overlap t (C j),by
    have := h₁ x j; omega⟩,fun z j ↦
      ⟨min n ((z j).val + overlap t (C j) - m),by omega⟩,?_⟩
  intro x
  funext j
  apply Fin.ext
  simp only [BinaryAux.code]
  have := h₂ x j
  have := BinaryAux.overlap_le (flip t x.val) (C j)
  omega

end

/-- Every overlap can change by at most the number of flipped bits. -/
theorem energy (k : ℕ) {S : Finset (Finset (Fin (dimension k)))} [Nonempty S]
    (t : Bits (dimension k)) {m d r : ℕ} (hs : ∀ A ∈ S, A.card = m)
    (hr : (2*m+1)^d * 2^(2*r) ≤ S.card) :
    ProjectionTest.Energy k (fun x : S ↦ FreshSphere.flip t x.val) (fun _ ↦ ()) d ((1/2:ℝ)^r) := by
  intro C f hf
  obtain ⟨a,v,hv⟩ := label t C hs
  simp only [hv]
  refine LocalReserve.selection r a (fun i x ↦ f () (v i) (FreshSphere.flip t x.val))
    (fun i ↦ LocalReserve.unit _ (hf _ _) _ (injective t)) ?_
  simpa only [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe] using hr

end

/-! ## The size and modulus of the auxiliary LWE family -/

section

/-- The parameters controlling the projection depend on the outer
security parameter. The algorithm samples the same stored keys. -/
def rounds (k : ℕ) := Nat.log 2 (span k)
def index (k : ℕ) := Nat.sqrt (span k * rounds k)
def aux (k : ℕ) := 2*rounds k * width (index k)
def amount (k : ℕ) := 128*(rounds k)^3

open scoped Topology

section

variable (k : ℕ)
local notation "K" => (k+1)
local notation "L" => span k
local notation "r" => rounds k
local notation "j" => index k
local notation "w" => width (index k)

theorem growing : Tendsto rounds atTop atTop := by
  refine tendsto_atTop.2 fun c ↦ ?_
  filter_upwards [eventually_ge_atTop (2^2^c)] with i hi
  exact Nat.le_log_of_pow_le (by decide) (Nat.le_log_of_pow_le (by decide) (hi.trans (Nat.le_succ i)))

theorem below : L*r ≤ w := (Nat.lt_succ_sqrt' _).le

theorem above (hr : 1 ≤ r) : w ≤ 4*(L*r) := by
  have hl : 0 < L := by
    by_contra! h
    simp [rounds,Nat.eq_zero_of_le_zero h] at hr
  have hx : 1 ≤ j := by
    rw [index,Nat.le_sqrt]
    exact Nat.mul_pos hl hr
  change (j+1)^2 ≤ _
  exact (Nat.pow_le_pow_left (show j+1 ≤ 2*j by omega) 2).trans (by
    rw [mul_pow,pow_two j]
    exact Nat.mul_le_mul_left 4 (Nat.sqrt_le _))

theorem below_outer : j ≤ k := by
  have hl : L ≤ k := Nat.le_of_lt_succ (Nat.log_lt_self 2 (Nat.succ_ne_zero k))
  have hu : r ≤ L := Nat.log_le_self _ _
  have hh : j*j ≤ k*k := (Nat.sqrt_le _).trans (Nat.mul_le_mul hl (hu.trans hl))
  nlinarith

theorem power (b : ℕ) (hk : 1 ≤ k) (hr : 2*(b+1) ≤ r) :
    k^b * k ≤ 2^w := by
  have hl : 1 ≤ L := Nat.le_log_of_pow_le (by decide) (by omega)
  have h : k^b * k ≤ 2^w := by
    rw [← pow_succ]
    have h₂ : k ≤ 2^(L+1) := (Nat.le_succ k).trans
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) K).le
    refine (Nat.pow_le_pow_left h₂ _).trans ?_
    rw [← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    refine le_trans ?_ (below k)
    nlinarith only [Nat.mul_le_mul_right (b+1) (show L+1 ≤ 2*L by omega),Nat.mul_le_mul_left L hr]
  exact h

theorem decay : negligible (fun i ↦ ENNReal.ofReal ((1/2:ℝ)^width (index i))) := by
  rw [negligible_ofReal_iff (fun _ ↦ by positivity)]
  intro b
  have ht : Tendsto (fun i : ℕ ↦ (i:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  refine squeeze_zero' (Eventually.of_forall fun i ↦ by positivity) ?_ ht
  filter_upwards [growing.eventually (eventually_ge_atTop (2*(b+1))),eventually_ge_atTop 1]
    with k hr hk
  have h := power k b hk hr
  change (k:ℝ)^b * (1/2:ℝ)^width (index k) ≤ (k:ℝ)⁻¹
  rw [div_pow,one_pow,← mul_div_assoc,mul_one,← one_div,div_le_div_iff₀
    (by positivity) (by positivity),one_mul]
  exact_mod_cast h

end

end

/-! ## Capacity for all projected labels -/

section

variable (k : ℕ)
local notation "K" => (k+1)
local notation "L" => span k
local notation "r" => rounds k
local notation "w" => width (index k)
local notation "d" => aux k
local notation "m" => amount k
local notation "N" => dimension k

theorem code_le (hr : 1 ≤ r) : 2*m+1 ≤ 2^(12*r) := by
  have hh := Nat.pow_le_pow_left (Nat.lt_pow_self (n := r) (by decide : 1 < 2)).le 3
  have hl := Nat.pow_le_pow_left hr 3
  calc
    _ ≤ 2^9*(2^r)^3 := by unfold amount; omega
    _ = 2^(9+r*3) := by rw [pow_add,pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

theorem space (hr : 1 ≤ r) : 12*r*d+2*w ≤ L*m := by
  have he : 2*w ≤ 2*r^2*w := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by positivity))
  calc
    _ ≤ 26*r^2*w := by unfold aux; nlinarith only [he]
    _ ≤ 26*r^2*(4*(L*r)) := Nat.mul_le_mul_left _ (above k hr)
    _ = L*(104*r^3) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by decide : 104 ≤ 128))

theorem capacity (hr : 1 ≤ r) : (2*m+1)^d * 2^(2*w) ≤ K^m := by
  calc
    _ ≤ (2^(12*r))^d * 2^(2*w) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (code_le k hr) _)
    _ = 2^(12*r*d+2*w) := by rw [pow_add,pow_mul 2 (12*r) d]
    _ ≤ 2^(L*m) := Nat.pow_le_pow_right (by decide) (space k hr)
    _ ≤ _ := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (Nat.succ_ne_zero k)) _

theorem sparsity (c : ℕ) : ∀ᶠ i in atTop, c * amount i ≤ span i := by
  filter_upwards [growing.eventually
    (eventually_polynomial_lt (Polynomial.C c * (128 * Polynomial.X^3))),
      growing.eventually (eventually_ge_atTop 1)] with i hi hr
  have hh : span i ≠ 0 := by
    intro h
    simp [rounds,h] at hr
  refine le_trans ?_ (Nat.pow_log_le_self 2 hh)
  simpa only [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_ofNat,
    Polynomial.eval_pow,Polynomial.eval_X] using! hi.le

theorem enough (hm : m ≤ L) : K*(4*m) ≤ N := by
  have h : 4*m ≤ 2*K^2 := by
    have hx : m ≤ k := hm.trans (Nat.le_of_lt_succ (Nat.log_lt_self 2 (Nat.succ_ne_zero k)))
    nlinarith
  rw [Switch.Slice.Partial.Graph.Owners.Combined.Active.size_eq]
  refine (Nat.mul_le_mul_left _ h).trans ?_
  rw [← mul_assoc,mul_comm K,mul_assoc,← pow_succ']
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide))

end

end FormalProof4FHE.LWE.GSWOneCircular.FreeSet
