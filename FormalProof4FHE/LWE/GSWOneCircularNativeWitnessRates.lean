import FormalProof4FHE.LWE.GSWOneCircularNativeWitnessFirst

/-! # Sizes of the free sets in two stages of random restrictions -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeWitness
open Prediction BooleanRestriction

section

open OracleComp Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey GSWSampling Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open StoredParity.Circuit StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Mini.Remix (atRoot)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection
open Lift.Full.Leakage.Slice.Cycle (scaled)

variable (k : ℕ)
local notation "glen" => NativeAux.bits k

def active (i : ℕ) := NativeAux.bits i + 3*(i+1)^2

def factor := 8*36^7 + 18

theorem active_square : (active k)^2 ≤ factor * (k+1)^7 := by
  have he : glen = 2*(atRoot k+1)^7 := by
    unfold NativeAux.bits
    rw [dim_formula]
    unfold width scale
    ring
  unfold active factor
  calc
    _ ≤ 2*glen^2 + 2*(3*(k+1)^2)^2 := by nlinarith [sq_nonneg ((glen:ℤ) - 3*(k+1)^2)]
    _ = 8*((atRoot k+1)^2)^7 + 18*(k+1)^4 := by rw [he]; ring
    _ ≤ 8*(36*(k+1))^7 + 18*(k+1)^7 := by
      have hx := HelperEntropy.root_upper k
      gcongr
      all_goals omega
    _ = _ := by ring

def stages (d p : ℕ) := 2*(d+2)*(p+1)

def time (d p i : ℕ) := depthBound (stages d p) i

def middle (d p i : ℕ) :=
  active i * ((2*(8*time d p i)+1)^d * time d p i)

def needed (d p i w : ℕ) := middle d p i * ((2*(8*w)+1) * time d p i)

def Fits (p i w : ℕ) := 0 < w ∧ w^(2*(p+1)) ≤ (i+1)^(3*p)

variable (d p : ℕ)
local notation "U" => active k
local notation "V" => middle d p k
local notation "t" => time d p k

theorem lower : 2 ≤ t := depth_lower _ _

theorem middle_le (w : ℕ) : V ≤ needed d p k w := by
  have ht : 2 ≤ t := lower k d p
  exact Nat.le_mul_of_pos_right _ (show 0 < (2*(8*w)+1)*t by positivity)

theorem active_le : U ≤ V := by
  have ht : 2 ≤ t := lower k d p
  exact Nat.le_mul_of_pos_right _ (show 0 < (2*(8*t)+1)^d*t by positivity)

def multiplier (i : ℕ) := factor * (17^(i+1))^2

theorem needed_square {w : ℕ} (hw : 0 < w) :
    (needed d p k w)^2 ≤ (k+1)^7 * (multiplier d * t^(2*(d+2)) * w^2) := by
  have ht : 2 ≤ t := lower k d p
  have he : needed d p k w ≤ U * ((17*t)^d * t) * ((17*w)*t) := by
    unfold needed middle
    exact Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) d)))
      (Nat.mul_le_mul_right _ (by omega))
  calc
    _ ≤ (U * ((17*t)^d * t) * ((17*w)*t))^2 := Nat.pow_le_pow_left he 2
    _ = U^2 * ((17^(d+1))^2 * t^(2*(d+2)) * w^2) := by
      rw [mul_comm 2 (d+2),pow_mul]
      simp only [mul_pow,pow_add]
      ring
    _ ≤ (factor * (k+1)^7) * ((17^(d+1))^2 * t^(2*(d+2)) * w^2) :=
      Nat.mul_le_mul_right _ (active_square k)
    _ = _ := by unfold multiplier; ring

theorem room_multiple (c : ℕ) :
    ∀ᶠ i in atTop, ∀ w, Fits p i w → c * needed d p i w ≤ dimension i := by
  filter_upwards [depth_space (stages d p) ((c^2 * multiplier d)^(p+1))] with i hi
  intro w hw
  let τ := time d p i
  have ht : 1 ≤ τ := (by decide : 1 ≤ (2:ℕ)).trans (lower i d p)
  have h₁ : ((c^2 * multiplier d) * τ^(2*(d+2)))^(p+1) ≤ i+1 := by
    rw [mul_pow,← pow_mul]
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right ht
      (Nat.le_succ (stages d p)))).trans hi
  have h₂ : (c^2 * multiplier d) * τ^(2*(d+2)) * w^2 ≤ (i+1)^3 := by
    apply le_of_pow_le_pow_left₀ (by omega : p+1 ≠ 0) (Nat.zero_le _)
    rw [mul_pow,← pow_mul,← pow_mul]
    refine (Nat.mul_le_mul h₁ hw.2).trans ?_
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have h₃ : c * needed d p i w ≤ (i+1)^5 := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ (0:ℕ)) (Nat.zero_le _)
    rw [mul_pow]
    refine (Nat.mul_le_mul_left _ (needed_square i d p hw.1)).trans ?_
    calc
      _ = (i+1)^7 * ((c^2 * multiplier d) * τ^(2*(d+2)) * w^2) := by ring
      _ ≤ (i+1)^7 * (i+1)^3 := Nat.mul_le_mul_left _ h₂
      _ = _ := by rw [← pow_add,← pow_mul]
  rw [dim_formula]
  exact h₃.trans (Nat.le_mul_of_pos_left _ (by decide))

theorem room :
    ∀ᶠ i in atTop, ∀ w, Fits p i w → needed d p i w ≤ dimension i := by
  simpa only [one_mul] using room_multiple d p 1

theorem sizes :
    ∀ᶠ i in atTop, active i ≤ middle d p i ∧ middle d p i ≤ dimension i := by
  filter_upwards [room d p] with i hi
  exact ⟨active_le i d p,(middle_le i d p 1).trans (hi 1
    ⟨by decide,by rw [one_pow]; exact one_le_pow₀ (by omega)⟩)⟩

theorem rank_bound :
    ∀ᶠ i in atTop, (2*active i+1)^time d p i * 2^(NativeAux.bits i+2*i) ≤ 2^active i := by
  let P : Polynomial ℕ := 4 * (Polynomial.X+1)^5 + 1
  filter_upwards [depth_space (stages d p) 1,sizes d p,eventually_polynomial_lt P]
    with i ht hs hm
  rw [one_mul] at ht
  have hd : time d p i ≤ i+1 := (Nat.le_self_pow
    (by omega : stages d p + 1 ≠ 0) _).trans ht
  have hx : 2*active i+1 ≤ 2^i := by
    have hu := hs.1.trans hs.2
    rw [dim_formula] at hu
    simp only [P,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
      Polynomial.eval_ofNat,Polynomial.eval_X,Polynomial.eval_one] at hm
    omega
  refine (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hx _)).trans ?_
  rw [← pow_mul,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have h₁ : i*time d p i ≤ (i+1)^2 := by
    rw [sq]
    exact Nat.mul_le_mul (Nat.le_succ _) hd
  unfold active
  have h₂ := Nat.le_self_pow (by decide : 2 ≠ 0) (i+1)
  omega

noncomputable def total (d p m i : ℕ) :=
  costBound m d (middle d p i) (active i) (time d p i)

theorem total_negligible (P : Polynomial ℕ) :
    negligible (fun i ↦ ENNReal.ofReal (total d p (P.eval i) i)) := by
  let B : Polynomial ℕ := 2 * (Polynomial.X+1)^5
  refine negligible_of_eventuallyLE ?_
    (scaled ((P+1)^d * (B+1) + B) (depth_negligible (stages d p)))
  filter_upwards [sizes d p] with i hi
  have hv : middle d p i ≤ B.eval i := by
    have hv := hi.2
    rw [dim_formula] at hv
    simpa [B] using hv
  have hu := hi.1.trans hv
  apply ENNReal.ofReal_le_ofReal
  simp only [total,costBound,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_one,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_one,time]
  conv_rhs => rw [add_mul,mul_assoc]
  gcongr

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeWitness
