import FormalProof4FHE.LWE.GSWOneCircularNativeDiagonalGrid

/-! # Interactive observers with one separated mask column -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeDiagonal
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
open Extrapolate (score)
open Mini.Remix (atRoot smaller)
open NativeBias (uniform_average iid_average)
open NativeSpan (mass applyRow matrix_kernel)
open NativeMeasure (adjust countAt parity applyBit law)
open LeftoverHash (binarySubsetSum)
open TFHE.NoiseBounds
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)

/-! ## Two-party protocols and Walsh energy -/

section

variable {n : ℕ}
local notation "Bs" => Bits n
local notation "Rect" => Bits n → Bits n → ℝ
open NativeSparse (Tree Random)

theorem energy_add (F H : Rect) :
    energy (fun s x ↦ F s x + H s x) ≤ 2 * (energy F + energy H) := by
  have he (s : Bs) : probe s (fun x ↦ F s x + H s x) =
      probe s (F s) + probe s (H s) := by
    simp only [probe,mul_add,Finset.expect_add_distrib]
  simp only [energy,he,← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro s _
  nlinarith [sq_nonneg (probe s (F s) - probe s (H s))]

theorem tree_energy {b : ℕ} {F : Rect} (h : Tree 1 b F) (r : Bs → ℝ) :
    energy (fun s x ↦ F s x * r x) ≤ (2:ℝ)^b * (𝔼 x, (r x)^2) := by
  induction h generalizing r with
  | @leaf b p f hp hf =>
    have he (s : Bs) : probe s (fun x ↦ p s * f x * r x) =
        p s * probe s (fun x ↦ f x * r x) := by
      simp only [probe,Finset.mul_expect,mul_assoc,mul_left_comm (p s)]
    simp only [energy,he,mul_pow]
    calc
      _ ≤ ∑ s, (probe s (fun x ↦ f x * r x))^2 := by
        refine Finset.sum_le_sum fun s _ ↦ mul_le_of_le_one_left (sq_nonneg _) ?_
        rw [← sq_abs]
        exact (pow_le_pow_left₀ (abs_nonneg _) (hp s) 2).trans (by norm_num)
      _ = 𝔼 x, (f x * r x)^2 := by rw [parseval,Fintype.expect_eq_sum_div_card]
      _ ≤ 𝔼 x, (r x)^2 := by
        refine Finset.expect_le_expect fun x _ ↦ ?_
        rw [mul_pow,← sq_abs (f x)]
        exact mul_le_of_le_one_left (sq_nonneg _)
          ((pow_le_pow_left₀ (abs_nonneg _) (hf x) 2).trans (by norm_num))
      _ ≤ _ := le_mul_of_one_le_left (Finset.expect_nonneg fun x _ ↦ sq_nonneg _)
        (one_le_pow₀ (by norm_num))
  | @left b F G t _ _ hu hv =>
    rw [pow_succ',mul_assoc,two_mul]
    refine le_trans ?_ (add_le_add (hu r) (hv r))
    simp only [energy,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro s _
    cases t s <;> simp only [Bool.false_eq_true,ite_true,ite_false] <;>
      first | exact le_add_of_nonneg_left (sq_nonneg _) | exact le_add_of_nonneg_right (sq_nonneg _)
  | @right b F G t _ _ hu hv =>
    let u : Bs → ℝ := fun x ↦ if t x then r x else 0
    let v : Bs → ℝ := fun x ↦ if t x then 0 else r x
    have he : (fun s x ↦ (if t x then F s x else G s x) * r x) =
        (fun s x ↦ F s x * u x + G s x * v x) := by
      funext s x
      cases hx : t x <;> simp [u,v,hx]
    have hw : (𝔼 x, (u x)^2) + (𝔼 x, (v x)^2) = 𝔼 x, (r x)^2 := by
      rw [← Finset.expect_add_distrib]
      apply Finset.expect_congr rfl
      intro x _
      cases hx : t x <;> simp [u,v,hx]
    rw [he,pow_succ',mul_assoc,← hw,mul_add ((2:ℝ)^b)]
    exact (energy_add (fun s x ↦ F s x * u x) (fun s x ↦ G s x * v x)).trans
      (mul_le_mul_of_nonneg_left (add_le_add (hu u) (hv v)) (by norm_num))

theorem weighted_square {I : Type} [Fintype I] {p : I → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hs : (∑ i, p i) = 1) (f : I → ℝ) :
    (∑ i, p i * f i)^2 ≤ ∑ i, p i * (f i)^2 := by
  let z := ∑ i, p i * f i
  calc
    _ = ∑ i, p i * (2 * z * f i - z^2) := by
      simp only [mul_sub,mul_left_comm (p _) (2 * z),Finset.sum_sub_distrib,
        ← Finset.mul_sum,← Finset.sum_mul,hs,one_mul]
      unfold z
      ring
    _ ≤ _ := Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (f i - z)]) (hp i)

theorem energy_mix {I : Type} [Fintype I] {p : I → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hs : (∑ i, p i) = 1)
    (F : I → Rect) {L : ℝ} (h : ∀ i, energy (F i) ≤ L) :
    energy (fun s x ↦ ∑ i, p i * F i s x) ≤ L := by
  have he (s : Bs) : probe s (fun x ↦ ∑ i, p i * F i s x) =
      ∑ i, p i * probe s (F i s) := by
    simp only [probe,Finset.mul_sum,Finset.expect_sum_comm,
      mul_left_comm _ (p _),Finset.mul_expect]
  simp only [energy,he]
  refine (Finset.sum_le_sum (s := Finset.univ)
    (fun s _ ↦ weighted_square hp hs (fun i ↦ probe s (F i s)))).trans ?_
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  calc
    _ ≤ ∑ i, p i * L := Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (h i) (hp i)
    _ = L := by rw [← Finset.sum_mul,hs,one_mul]

theorem random_energy {b : ℕ} {F : Rect} (h : Random 1 b F) : energy F ≤ (2:ℝ)^b := by
  obtain ⟨I,hI,p,B,hp,hs,hb,he⟩ := h
  rw [show F = fun s x ↦ ∑ i, p i * B i s x from funext fun s ↦ funext (he s)]
  apply energy_mix hp hs B
  intro i
  simpa using tree_energy (hb i) (fun _ ↦ 1)

end

/-! ## Separating one mask column from the rest of a stored key -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "offer" => ViewObserver k
local notation "Col" => Fin (count k)
local notation "rawTest" D:arg => liftObserver (native k) (dimension k) (publicSamples k) D

local notation "firstRow" => NativePublic.first k
local notation "j₀" => publicColumn (native k) (n := N) (p := pub) (NativePublic.first k)

open NativeBias (mean_uniform mean_law)

open NativeHalf (roll halve applyStep after addTop reduce)
open NativePublic (bump lifted permute)
open NativeMeasure (slide check)
local notation "Ix" => Equiv.Perm (Fin (count k))
local notation "Pair" => Bool → ZMod (modulus k)
local notation "Vec" => Fin (dimension k) → ZMod (modulus k)
local notation "Pos" => Fin (dimension k)

def place (j : Col) (Y : Obs) (A : Vec) : Obs :=
  ((fun i ↦ Function.update (Y.1 i) j (A i)), Y.2)

def panel (π : Ix) (Z X : Obs) (l : ℕ) (p : Pair) (b : Bool) (s x : Ks) : Obs :=
  permute π (grid k X l p s x b) + Z

theorem same_column (X : Obs) (l : ℕ) (p : Pair) (b : Bool) (s r x : Ks) (i : Pos) :
    (grid k X l p s x b).1 i j₀ = (grid k X l p r x b).1 i j₀ := by
  unfold grid
  induction l with
  | zero =>
    simp only [Function.iterate_zero_apply,Prod.fst_add,Matrix.add_apply,
      (NativeHalf.public_clean k firstRow s).1,(NativeHalf.public_clean k firstRow r).1]
  | succ l ih =>
    simp only [Function.iterate_succ_apply',NativeHalf.roll_at]
    exact congrArg NativeHalf.rotate ih

theorem same_rest (X : Obs) (l : ℕ) (p : Pair) (b : Bool) (s x y : Ks) (i : Pos)
    (j : Col) (hj : j ≠ j₀) :
    (grid k X l p s x b).1 i j = (grid k X l p s y b).1 i j := by
  unfold grid
  induction l with
  | zero =>
    have hz (a : Ks) : (adjust k a false).1 i j = 0 := by
      simp only [adjust,NativeMeasure.slide,Pi.single_eq_of_ne hj,mul_zero]
    simp only [Function.iterate_zero_apply,Prod.fst_add,Matrix.add_apply,hz]
  | succ l ih =>
    simp only [Function.iterate_succ_apply',NativeHalf.roll_ne _ _ hj]
    exact ih

theorem panel_eq (π : Ix) (Z X : Obs) (l : ℕ) (p : Pair) (b : Bool) (s x : Ks) :
    panel k π Z X l p b s x = place k (π.symm j₀) (panel k π Z X l p b s (blank k))
      (fun i ↦ (panel k π Z X l p b (blank k) x).1 i (π.symm j₀)) := by
  refine Prod.ext (funext fun i ↦ funext fun j ↦ ?_) rfl
  by_cases hj : j = π.symm j₀
  · subst j
    simp only [place,panel,Function.update_self,Prod.fst_add,permute,Matrix.add_apply,
      NativePublic.cols,Equiv.apply_symm_apply,same_column k X l p b s (blank k)]
  have he : π j ≠ j₀ := fun e ↦ hj (π.eq_symm_apply.mpr e)
  simp only [place,panel,Function.update_of_ne hj,Prod.fst_add,permute,Matrix.add_apply,
    NativePublic.cols,same_rest k X l p b s x (blank k) i (π j) he]

noncomputable def accept (d : offer) (Y : Obs) : ℝ :=
  Pr[= true | d (save Y)].toReal

theorem pair_panel (d : offer) (π : Ix) (Z X : Obs) (l : ℕ) (p : Pair) :
    pair k (rawTest (lifted k π Z d)) X l p =
      fun s x ↦ accept k d (panel k π Z X l p false s x) -
        accept k d (panel k π Z X l p true s x) := by
  funext s x
  simp only [pair,liftObserver,lifted,accept,panel,unpack,readView_storeTranscript]

end

/-! ## Interaction between an arbitrary column and its complement -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Obs" => HelperEntropy.Observation k
local notation "pub" => publicSamples k
local notation "offer" => ViewObserver k

local notation "j₀" => publicColumn (native k) (n := N) (p := pub) (NativePublic.first k)
local notation "budget" => NativeHints.budget k
local notation "Test" => HelperEntropy.Observation k → ProbComp Bool

open NativeBias (mean_uniform mean_law)

open NativeHalf (roll halve applyStep after addTop reduce)
open NativePublic (bump lifted permute)
open NativeMeasure (slide check)
local notation "Ix" => Equiv.Perm (Fin (count k))
local notation "Pair" => Bool → ZMod (modulus k)

open NativeSparse (Random)

/-- Test any key with a single mask column supplied separately.
The body at that same position stays with the rest of the key.
The parties share randomness and may interact in either order. -/
def Interactive (b : ℕ) (d : offer) :=
  ∀ j, Random 1 b (fun Y A ↦ accept k d (place k j Y A))

theorem interactive_energy (b : ℕ) (d : offer) (h : Interactive k b d)
    (π : Ix) (Z X : Obs) (l : ℕ) (p : Pair) (c : Bool) :
    energy (fun s x ↦ accept k d (panel k π Z X l p c s x)) ≤ (2:ℝ)^b := by
  let Y := fun s ↦ panel k π Z X l p c s (blank k)
  let A := fun x i ↦ (panel k π Z X l p c (blank k) x).1 i (π.symm j₀)
  have he : (fun s x ↦ accept k d (panel k π Z X l p c s x)) =
      fun s x ↦ accept k d (place k (π.symm j₀) (Y s) (A x)) :=
    funext fun s ↦ funext fun x ↦ congrArg (accept k d) (panel_eq k π Z X l p c s x)
  rw [he]
  exact random_energy ((h (π.symm j₀)).pull Y A)

theorem interactive_local (b : ℕ) (d : offer) (h : Interactive k b d)
    (hb : b + 2 ≤ HelperEntropy.remaining k) : Local k d := by
  intro π Z X l p
  rw [pair_panel]
  have hh := interactive_energy k b d h π Z X l p
  refine (energy_sub _ _).trans ((mul_le_mul_of_nonneg_left (add_le_add (hh false) (hh true))
    (by norm_num : (0:ℝ) ≤ 2)).trans ?_)
  rw [NativeHints.budget,Nat.cast_pow,Nat.cast_ofNat]
  calc
    _ = (2:ℝ)^(b+2) := by rw [pow_add]; ring
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) hb

theorem interactive_original (hl : Hard dimension) (P : Polynomial ℕ)
    (d : ∀ i, ViewObserver i) (hd : Small d P)
    (h : ∀ᶠ i in atTop, ∃ b, b + 2 ≤ HelperEntropy.remaining i ∧ Interactive i b (d i)) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i) (d i))) := by
  refine original_secure hl P d hd ?_
  filter_upwards [h] with i hi
  obtain ⟨b,hb,ha⟩ := hi
  exact interactive_local i b _ ha hb

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeDiagonal
