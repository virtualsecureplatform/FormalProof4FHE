import FormalProof4FHE.LWE.GSWOneCircularTaggedExactTransfer

/-! # Choosing a correction and its low residue after seeing the secret -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.TaggedExact
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

open Tangent.Clique.Direct.Square (mix_score)
open IntervalCover.Circuit.Gates.Decode (budget)

open NativePublic (bump)

open ResponsePad (distance blind)

open DigitSlice (avg)

/-! ## Bounding the cost of the selected low residue -/

section

variable {k d n : ℕ}
local notation "R" => ZMod (modulus k)
local notation "Ks" => Bits d
local notation "Test" => BatchTranscript (ZMod (modulus k)) d n → ProbComp Bool
local notation "S" => batch (modulus k) d n (width k)
local notation "ideal" => ($ᵗ BatchTranscript (ZMod (modulus k)) d n)
local notation "price" => FirstMask.price d n (width k)
local notation "V" => Fin d → ZMod (modulus k)

variable (χ : ProbComp (ZMod (modulus k))) (Z : Bits d → Fin n → ZMod (modulus k))
local notation "SetC" => Finset (Fin n)
variable (T : Finset (Fin n)) (c : Fin n)
local notation "form" s:arg a:arg => binaryEmbed s ⬝ᵥ a
local notation "post" a:arg y:arg F:arg => ExactSample.replace c F a y
local notation "now" s:arg => table χ Z T s
local notation "poly" a:arg => FirstMask.price d n (width k) + a
local notation "loss" l:arg => (2:ℝ)^l

noncomputable def mean (F : Test) := 𝔼 s, FixedBlock.distance (now s) F

def Good (a : ℕ) (δ : ℝ) := ∀ F : Test, Mixture S F a → mean χ Z T F ≤ δ

theorem base (F : Test) : mean χ Z ∅ F = TableMoment.mean χ Z F := by
  simp only [mean,FixedBlock.distance,empty,TableMoment.mean]

noncomputable def readAt (F : Test) (l : ℕ) (s : Ks) (a : V) (z : R) :=
  avg k l (fun y ↦ score (now s) (post a y F)) z

theorem period (F : Test) (l : ℕ) (s : Ks) (a : V) (z : R) :
    readAt χ Z T c F l s a z = readAt χ Z T c F l s a ((z.val % 2^l : ℕ) : R) := by
  have hz : ((z.val % 2^l : ℕ) : R) + 2^l*((z.val/2^l : ℕ) : R) = z := by
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,ZMod.natCast_zmod_val] using
      congrArg (fun i : ℕ ↦ (i:R)) (Nat.mod_add_div z.val (2^l))
  rw [readAt,readAt,← DigitSlice.periodic k l _ ((z.val % 2^l : ℕ) : R)
    ((z.val/2^l : ℕ) : R),hz]

theorem at_word {b : ℕ} {δ : ℝ} (ht : Good χ Z T (poly b) δ) (h₀ : Good χ Z ∅ (poly b) δ)
    (F : Test) (hf : Mixture S F b) (l : ℕ) (a : V) (z : R) :
    (𝔼 s, |readAt χ Z T c F l s a z - readAt χ Z ∅ c F l s a z|) ≤ δ+δ := by
  let G : Test := Color.mix fun u : R ↦ post a (z+2^l*u) F
  have hg : Mixture S G (poly b) :=
    JointCompression.mixture ($ᵗ R) (D := fun u ↦ post a (z+2^l*u) F)
      (fun _ ↦ ExactSample.fit c hf _ _)
  have he (D : SetC) (s : Ks) : readAt χ Z D c F l s a z = score (table χ Z D s) G := by
    unfold G
    rw [mix_score]
    rfl
  simp only [he]
  refine (Finset.expect_le_expect fun s _ ↦ abs_sub_le _ (score ideal G) _).trans ?_
  rw [Finset.expect_add_distrib]
  exact add_le_add (ht _ hg) (by simpa only [mean,FixedBlock.distance,abs_sub_comm] using h₀ _ hg)

theorem compare_low {b : ℕ} {δ : ℝ} (ht : Good χ Z T (poly b) δ) (h₀ : Good χ Z ∅ (poly b) δ)
    (F : Test) (hf : Mixture S F b) (l : ℕ) :
    (𝔼 s, |exposed χ Z T c s F l - exposed χ Z ∅ c s F l|) ≤ loss l * (δ+δ) := by
  simp only [exposed,← Finset.expect_sub_distrib]
  refine (Finset.expect_le_expect fun s _ ↦ Finset.abs_expect_le _ _).trans ?_
  rw [Finset.expect_comm]
  refine Finset.expect_le Finset.univ_nonempty ?_
  intro a _
  change (𝔼 s, |readAt χ Z T c F l s a (form s a) - readAt χ Z ∅ c F l s a (form s a)|) ≤ _
  conv_lhs =>
    arg 2
    ext s
    rw [period,period χ Z ∅]
  rw [show (2:ℝ)^l = (↑(2^l : ℕ):ℝ) by norm_cast]
  exact LowInnerProduct.choose (2^l)
    (fun s i ↦ readAt χ Z T c F l s a i.val - readAt χ Z ∅ c F l s a i.val)
    (fun s ↦ ⟨(binaryEmbed s ⬝ᵥ a).val % 2^l,Nat.mod_lt _ (by positivity)⟩)
    (fun _ ↦ at_word χ Z T c ht h₀ F hf l a _)

end

/-! ## Two possible products at the new position -/

section

variable {k d n : ℕ}
local notation "R" => ZMod (modulus k)
local notation "Ks" => Bits d
local notation "Test" => BatchTranscript (ZMod (modulus k)) d n → ProbComp Bool
local notation "S" => batch (modulus k) d n (width k)
local notation "W" => width k
local notation "ideal" => ($ᵗ BatchTranscript (ZMod (modulus k)) d n)
local notation "price" => FirstMask.price d n (width k)
local notation "mag" => LatticeCrypto.centeredRepr

variable (χ : ProbComp (ZMod (modulus k))) (Z : Bits d → Fin n → ZMod (modulus k))

variable (T : Finset (Fin n)) (c : Fin n)
local notation "tag" s:arg => Z s c
local notation "updated" s:arg => table χ Z (insert c T) s
local notation "now" s:arg => table χ Z T s
local notation "Fee" a:arg => 4 * FirstMask.price d n (width k) + a
local notation "highStep" l:arg => (2 : ZMod (modulus k))^l

theorem smaller {a b : ℕ} (h : a ≤ b) {δ : ℝ} (hs : Good χ Z T b δ) :
    Good χ Z T a δ := fun F hf ↦ hs F (budget hf h)

theorem reader_cost {a : ℕ} {F : Test} (hf : Mixture S F a) (B : ℕ) (z : R) :
    Mixture S (reader c B z F) (3*price+a) := by
  rw [show 3*price+a = price+(price+(price+a)) by omega]
  exact ResponsePad.insert_cost _ (CleanSample.fit c B (ResponsePad.insert_cost _ hf))

theorem uniform_pad (h : R) (G : Test) : score ideal (blind h c G) = score ideal G := by
  rw [blind,mix_score]
  exact (Finset.expect_congr rfl fun u _ ↦ TableParity.translated G (bump c (h*u))).trans
    (Finset.expect_const Finset.univ_nonempty _)

theorem at_tag {a : ℕ} {δ : ℝ} (ht : Good χ Z T (Fee a) δ)
    (F : Test) (hf : Mixture S F a) (h : R) (B : ℕ) (z : R) :
    (𝔼 s, distance (now s) h c (reader c B z F)) ≤ δ+δ := by
  let G := reader c B z F
  have hg := reader_cost c hf B z
  have hi := uniform_pad c h (reader c B z F)
  simp only [distance]
  refine (Finset.expect_le_expect fun s _ ↦ abs_sub_le _ (score ideal G) _).trans ?_
  rw [Finset.expect_add_distrib]
  refine add_le_add (ht G (budget hg (by omega))) ?_
  have hy := ht (blind h c G) (budget (ResponsePad.blind_cost h c hg) (by omega))
  unfold G at hy ⊢
  simpa only [mean,FixedBlock.distance,hi,abs_sub_comm] using hy

theorem changed {a B r : ℕ} {δ : ℝ} (ht : Good χ Z T (Fee a) δ)
    (hc : c ∉ T) (hr : r < W) (hB : 2*B ≤ 2^r)
    (he : ∀ e ∈ support χ, (mag e).natAbs ≤ B) (z : R)
    (hz : ∀ s, tag s = 0 ∨ tag s = z) (F : Test) (hf : Mixture S F a) :
    (𝔼 s, distance (updated s) (highStep (r+1)) c F) ≤
      ((2*B+1:ℕ):ℝ) * ((δ+δ)+(δ+δ)) := by
  simp only [transfer χ Z T c hc hr hB (dvd_refl (highStep (r+1))) he,← Finset.mul_expect]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  let H := fun (s : Ks) (y : R) ↦ distance (now s) (highStep (r+1)) c (reader c B y F)
  have hh (s : Ks) : H s (tag s) ≤ H s 0 + H s z := by
    rcases hz s with hs|hs
    · rw [hs]; exact le_add_of_nonneg_right (abs_nonneg _)
    rw [hs]; exact le_add_of_nonneg_left (abs_nonneg _)
  refine (Finset.expect_le_expect fun s _ ↦ hh s).trans ?_
  rw [Finset.expect_add_distrib]
  exact add_le_add (at_tag χ Z T c ht F hf _ _ _) (at_tag χ Z T c ht F hf _ _ _)

end

end FormalProof4FHE.LWE.GSWOneCircular.TaggedExact
