import FormalProof4FHE.LWE.GSWOneCircularNativeSplitHintSecurity

/-! # Separating two projections of a binary secret -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.PairedCompression

open GSWSelfKey Prediction GSWSampling Security GSWStoredSecurityView
open RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open NativeCoupled (index mirror layout response sample common)
open NativeExtend (medium)
open LeftoverHash (binarySubsetSum)
open NativeBias (uniform_average iid_average)
open NativeLinearHint (signals advantageAt reroll offset)
open Restriction (join Masks)
open Sketch (accept)
open BoundedMoment
open Extrapolate (score)

/-! ## Replacing a compressed secret with an independent one given a short label -/

section

variable {n d q m : ℕ}
local notation "K" => Bits n

section

variable {L G : Type} [Fintype L] [AddCommGroup G] [Fintype G] (k : ℕ)
local notation "half" => (1 / 2 : ℝ)^k

/-- The test may depend on a short label of the source and on the entire public matrix. -/
theorem extract (z : K → L)
    (hc : Fintype.card L * Fintype.card G * 2^(2*k) ≤ 2^n)
    (J : L → (Fin n → G) → G → ℝ) (hf : ∀ l X w, |J l X w| ≤ 1) :
    |(𝔼 s, 𝔼 X, J (z s) X (binarySubsetSum X s)) -
      𝔼 s, 𝔼 X, 𝔼 w, J (z s) X w| ≤ half := by
  rw [← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans ?_
  change (𝔼 s, |NativeHints.deviation s (J (z s))|) ≤ _
  apply le_of_sq_le_sq _ (by positivity : 0 ≤ half)
  refine (NativeHints.labeled z J hf).trans ?_
  rw [div_pow,div_pow,one_pow,one_pow,← pow_mul,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  rw [mul_comm 2 k] at hc
  exact_mod_cast hc

/-- Replace the compressed left secret by the same compression of an
independent source. The label stays attached to the original source. -/
theorem separate (z : K → L)
    (hc : Fintype.card L * Fintype.card G * 2^(2*k) ≤ 2^n)
    (J : L → (Fin n → G) → G → ℝ) (hf : ∀ l X w, |J l X w| ≤ 1) :
    |(𝔼 s, 𝔼 X, J (z s) X (binarySubsetSum X s)) -
      𝔼 s, 𝔼 t, 𝔼 X, J (z s) X (binarySubsetSum X t)| ≤ half + half := by
  refine (abs_sub_le _ _ _).trans (add_le_add (extract k z hc J hf) ?_)
  rw [abs_sub_comm]
  refine uniform_average _ _ fun s ↦ ?_
  have hu := extract k (fun _ : K ↦ ()) (G := G) (by
    simp only [Fintype.card_unit,one_mul]
    refine le_trans ?_ hc
    exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (Fintype.card_pos_iff.mpr ⟨z s⟩)))
    (fun _ ↦ J (z s)) (fun _ ↦ hf (z s))
  simp only [Finset.expect_const Finset.univ_nonempty] at hu
  exact hu

end

end

/-! ## Counting the information in the binary projection -/

section

variable {n d q m : ℕ}
local notation "K" => Bits n
local notation "V" => Fin d → ZMod q
local notation "Key" => Fin n → Fin d → ZMod q
local notation "Project" => Fin n → Bits d
local notation "Aux" => Fin d → Fin (n+1)

def embed (Y : Project) : Masks q n d := Matrix.of fun i ↦ binaryEmbed (Y i)

def counts (Y : Project) (s : K) : Aux := fun j ↦
  ⟨∑ i, if s i ∧ Y i j then 1 else 0, by
    apply Nat.lt_succ_of_le
    refine le_trans (Finset.sum_le_sum (g := fun _ ↦ 1) (fun i _ ↦ ?_)) ?_
    · split <;> simp
    simp⟩

def reduceCounts (a : Aux) : V := fun j ↦ (a j).val

theorem counts_eq (s : K) (Y : Project) :
    binaryEmbed s ᵥ* (embed Y : Masks q n d) = reduceCounts (counts Y s) := by
  funext j
  simp only [vecMul,dotProduct,embed,Matrix.of_apply,binaryEmbed,
    reduceCounts,counts,Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases hs : s i <;> cases hy : Y i j <;> simp

variable [NeZero q] {L : Type} [Fintype L] (k : ℕ)
local notation "half" => (1 / 2 : ℝ)^k

/-- Each public binary dot product has at most n + 1 possible values.
Only the other projection uses a full residue per coordinate. -/
theorem paired (Y : Project) (z : K → L)
    (hc : Fintype.card L * (n+1)^d * q^d * 2^(2*k) ≤ 2^n)
    (J : L → (Key) → (V) → (V) → ℝ) (hf : ∀ l X v w, |J l X v w| ≤ 1) :
    |(𝔼 s, 𝔼 X, J (z s) X (binaryEmbed s ᵥ* embed Y) (binaryEmbed s ᵥ* Matrix.of X)) -
      𝔼 s, 𝔼 t, 𝔼 X, J (z s) X (binaryEmbed s ᵥ* embed Y) (binaryEmbed t ᵥ* Matrix.of X)| ≤
        half + half := by
  have he := separate k (fun s ↦ (z s,counts Y s)) (G := V)
    (by simpa only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,ZMod.card] using hc)
    (fun p X w ↦ J p.1 X (reduceCounts p.2) w) (fun _ _ _ ↦ hf _ _ _ _)
  simpa only [counts_eq,HelperEntropy.subset_eq] using he

end

/-! ## A label of up to one quarter of the secret length at cubic compression dimension -/

section

open Tangent.Clique.Direct.Reorder.Block (cubic)
open Tangent.Clique.Direct.Flip.Original (size size_eq)

def allowance (k : ℕ) : ℕ := 2^((k+1)^5/2)

private theorem count_size (u : ℕ) (hu : 1 ≤ u) : 2*u^5+1 ≤ 2^(7*u) := by
  have hp : 1 ≤ u^5 := Nat.one_le_pow _ _ hu
  calc
    _ ≤ 2^2*u^5 := by omega
    _ ≤ 2^2*(2^u)^5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (Nat.lt_two_pow_self (n := u)).le _)
    _ ≤ _ := by
      rw [← pow_mul,← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)

private theorem room (u : ℕ) (hu : 18 ≤ u) :
    u^5/2 + 7*u*u^3 + u^2*u^3 + 2*(u-1) ≤ 2*u^5 := by
  have h : 18*u^4 ≤ u^5 := by
    rw [pow_succ u 4,mul_comm (u^4)]
    exact Nat.mul_le_mul_right _ hu
  have ht : u ≤ u^4 := Nat.le_self_pow (by decide) _
  have h₁ : 7*u*u^3 = 7*u^4 := by ring
  have h₂ : u^2*u^3 = u^5 := by ring
  omega

theorem enough {k l : ℕ} (hk : 17 ≤ k) (hl : l ≤ allowance k) :
    l * (dimension k+1)^cubic k * (modulus k)^cubic k * 2^(2*k) ≤ 2^dimension k := by
  have hn : dimension k = 2*(k+1)^5 := by
    rw [← size_eq]
    simp only [size,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_pow,
      Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one]
  have hq : modulus k = 2^((k+1)^2) := by unfold modulus; rfl
  rw [hn,hq,cubic]
  refine le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul hl (Nat.pow_le_pow_left (count_size (k+1) (by omega)) _)))) ?_
  unfold allowance
  rw [← pow_mul,← pow_mul,← pow_add,← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by simpa using room (k+1) (by omega))

end

end FormalProof4FHE.LWE.GSWOneCircular.PairedCompression
