import FormalProof4FHE.LWE.GSWOneCircularDigitSliceGame

/-! # A uniform energy bound for all choices of phase -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.DigitSlice
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)

open GSWQuadraticPreimageGSW
open NativeParity (offset offset_run)
open NativeHints (address response)
open NativeInterior (outside)
open NativeBlock (Price)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open IntervalBits (frame mass translate out)
open NativeDiagonal (parseval)
open NativeMeasure (countAt parity)

/-! ## Conditioning the Walsh tables on arbitrary mask matrices -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "R" => ZMod (modulus k)
local notation "Mask" => PlantedMasks.Mask k
local notation "Body" => Correction.Affine.Body k
local notation "Col" => Fin (count k)
local notation "pub" => publicSamples k
local notation "row" => publicColumn (native k) (n := N) (p := pub)
local notation "Fun" => HelperEntropy.Observation k → ℝ
local notation "V" => Fin (dimension k) → ZMod (modulus k)

local notation "Rows" => Bits (dimension k) → Bits (dimension k) → ℝ
local notation "Replies" => Bits (dimension k) → Correction.Affine.Body k
open NativeDiagonal (energy energy_mean energy_sub energy_rank)

def maskAt (c : Col) (a : V) : Mask := fun i ↦ Pi.single c (a i)

def face (F : Fun) (c : Col) (j : ℕ) (A : Mask) (y : Replies) : Rows :=
  fun s x ↦ F (A + maskAt k c ((2:R)^j • (binaryEmbed x : V)),y s)

/-- The responses may be chosen separately at every row of the table.
Only one column of the mask varies, by adding 0 or 2^j in each row. -/
def Flat (F : Fun) (c : Col) (j : ℕ) (L : ℝ) :=
  ∀ A y, energy (face k F c j A y) ≤ L

theorem mask_add (c : Col) (a b : V) :
    maskAt k c (a+b) = maskAt k c a + maskAt k c b := by
  funext i
  simp only [maskAt,Pi.add_apply,Pi.single_add]
  rfl

theorem shifted (F : Fun) (c : Col) (j : ℕ) {L : ℝ} (h : Flat k F c j L)
    (A : Mask) (y : Replies) (u : V) (z : R) :
    energy (fun s x ↦ F ((A,y s) + addAt k c (draw k j x u) z)) ≤ L := by
  let B := A + maskAt k c ((2:R)^(j+1) • u)
  let y' := fun s ↦ y s + Pi.single c z
  have he : (fun s x ↦ F ((A,y s) + addAt k c (draw k j x u) z)) =
      face k F c j B y' := by
    funext s x
    change F (A + maskAt k c (draw k j x u),y' s) = _
    unfold face B draw
    rw [mask_add,add_comm (maskAt k c (_ • (binaryEmbed x : V))),← add_assoc]
  rw [he]
  exact h B y'

theorem half_energy (F G : Rows) {L : ℝ}
    (hf : energy F ≤ L) (hg : energy G ≤ L) :
    energy (fun s x ↦ (F s x - G s x)/2) ≤ L := by
  have he : energy (fun s x ↦ (F s x - G s x)/2) =
      energy (fun s x ↦ F s x - G s x)/4 := by
    unfold energy
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [NativeDiagonal.probe,div_eq_mul_inv,← mul_assoc,← Finset.expect_mul]
    ring
  rw [he]
  linarith [energy_sub F G]

theorem layer_half (j : ℕ) (G : R → ℝ) :
    layer k j G 0 =
      (avg k (j+1) G 0 - avg k (j+1) G (0 + 2^j))/2 := by
  unfold layer
  linarith [two_parts k j G 0]

theorem slice_energy (F : Fun) (c : Col) (j : ℕ) {L : ℝ} (h : Flat k F c j L)
    (A : Mask) (y : Replies) :
    energy (fun s x ↦ slice k F c j (A,y s) x) ≤ L := by
  have ha (u : V) (z : R) : energy (fun s x ↦ avg k (j+1)
      (fun a ↦ F ((A,y s) + addAt k c (draw k j x u) a)) z) ≤ L :=
    energy_mean (fun r s x ↦ F ((A,y s) + addAt k c (draw k j x u) (z+2^(j+1)*r)))
      (fun _ ↦ shifted k F c j h A y u _)
  unfold slice
  simp only [layer_half]
  exact energy_mean _ (fun u ↦ half_energy k _ _ (ha u 0) (ha u _))

end

/-! ## An energy bound uniform over arbitrary phases -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "W" => width k
local notation "Ks" => Bits (dimension k)
local notation "Body" => Correction.Affine.Body k
local notation "Col" => Fin (count k)
local notation "Fun" => HelperEntropy.Observation k → ℝ

local notation "Replies" => Bits (dimension k) → Correction.Affine.Body k
local notation "Card" => (Fintype.card (Bits (dimension k)) : ℝ)
open NativeDiagonal (energy energy_mean energy_sub energy_rank)

theorem selected (F : Fun) (c : Col) (j : ℕ) {L : ℝ} (h : Flat k F c j L)
    (v : Replies) : ∑ s, (coefficient k F s c j (v s))^2 ≤ L := by
  unfold coefficient
  refine (Finset.sum_le_sum (s := Finset.univ) (fun s _ ↦
    HelperEntropy.square_mean Finset.univ_nonempty
      (fun A ↦ weight k F s c j (frame k s (v s) A)))).trans ?_
  rw [← Finset.expect_sum_comm]
  exact Finset.expect_le Finset.univ_nonempty fun A _ ↦
    slice_energy k F c j h A (fun s ↦ binaryEmbed s ᵥ* A + v s)

theorem envelope (F : Fun) (c : Col) (j : ℕ) {L ε : ℝ} (h : Flat k F c j L)
    (he : 0 ≤ ε) (hL : L ≤ ε^2 * Card) :
    ∃ a : (Ks) → ℝ, (𝔼 s, a s) ≤ ε ∧
      ∀ s v, |coefficient k F s c j v| ≤ a s := by
  choose v _ hv using fun s ↦ Finset.exists_max_image Finset.univ
    (fun z ↦ |coefficient k F s c j z|) Finset.univ_nonempty
  let a := fun s ↦ |coefficient k F s c j (v s)|
  refine ⟨a,?_,fun s z ↦ hv s z (Finset.mem_univ _)⟩
  have ha : (𝔼 s, a s)^2 ≤ ε^2 := by
    refine (HelperEntropy.square_mean Finset.univ_nonempty a).trans ?_
    simp only [Fintype.expect_eq_sum_div_card,a,sq_abs]
    exact (div_le_iff₀ (by positivity : 0 < Card)).mpr ((selected k F c j h v).trans hL)
  exact le_of_sq_le_sq ha he

theorem room {b : ℕ} (hb : b + 2*k ≤ N) :
    (2:ℝ)^b ≤ ((1/2:ℝ)^k)^2 * Card := by
  have hc : Card = (2:ℝ)^N := by simp
  rw [hc,← pow_mul,div_pow,one_pow,one_div,← div_eq_inv_mul,le_div_iff₀ (by positivity),← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem budget (T : Finset (Fin (dimension k))) (F : Fun) {b : ℕ} (hb : b + 2*k ≤ N)
    (h : ∀ c l, l < W → Relevant k T c l → Flat k F c l ((2:ℝ)^b)) :
    Budget k T F ((1/2:ℝ)^k) :=
  fun c l hl hr ↦ envelope k F c l (h c l hl hr) (by positivity) (room k hb)

end

end FormalProof4FHE.LWE.GSWOneCircular.DigitSlice
