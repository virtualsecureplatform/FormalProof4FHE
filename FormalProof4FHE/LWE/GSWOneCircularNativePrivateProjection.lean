import FormalProof4FHE.LWE.GSWOneCircularNativePrivateDigit

/-! # A projection comparison for one reference class -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativePrivate
open Prediction

section

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open HelperEntropy
open NativeHints
open NativeAux

open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Mini.Remix (atRoot)
variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "im" => HelperEntropy.Image k
local notation "S" => StoredParity.Circuit.wires k
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "offer" => ViewObserver k

local notation "Tmat" => Fin N → HelperEntropy.Image k

open LeftoverHash (binarySubsetSum)
open Extrapolate (score)

local notation "Mask" => PlantedMasks.Mask k
local notation "Body" => Fin (count k) → ZMod (modulus k)
local notation "ScaleOK" => (atRoot k ≤ k)

open NativeCube (lowBits)
open NativeBias (correlated independentMean)
variable {a r : ℕ}
local notation "Move" => Bits (dimension k) → HelperEntropy.Observation k

local notation "H₀" => HelperEntropy.Image k →+ (Fin (count k) → ZMod (modulus k))
local notation "J₀" => (Fin N → HelperEntropy.Image k) → HelperEntropy.Image k → Ks → ℝ
local notation "mag" => LatticeCrypto.centeredRepr
open NativeBias (shiftedView Transfer uniform_average)

def rows (H : H₀) (T : Tmat) : Mask := Matrix.of fun i ↦ H (T i)

theorem aligned (H : H₀) (T : Tmat) (s : Ks) :
    binaryEmbed s ᵥ* rows k H T = H (binarySubsetSum T s) := by
  rw [binarySubsetSum,map_sum]
  funext c
  simp only [vecMul,dotProduct,rows,Matrix.of_apply,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  cases hs : s i <;> simp [binaryEmbed,hs]

theorem unmask (D : offer) (s : Ks) (A : Mask) (c : Body) :
    score (translated k s (A,c)) D =
      observeBody k D s (binaryEmbed s ᵥ* (-A) + c) := by
  rw [translate_body,neg_neg]

theorem perturb (D : offer) (s : Ks) (w : Obs) (H : H₀) (T : Tmat) (b : im)
    (hb : ∀ c, (mag (H b c)).natAbs ≤ GSWOneCircular.weight k) :
    |score (translated k s w) D -
      score (translated k s (w+(rows k H T,H (binarySubsetSum T s + b)))) D| ≤ penalty k := by
  obtain ⟨A,c⟩ := w
  rw [Prod.mk_add_mk,unmask,unmask,neg_add,vecMul_add,vecMul_neg,vecMul_neg,aligned,map_add]
  rw [show -(binaryEmbed s ᵥ* A) + -H (binarySubsetSum T s) +
      (c + (H (binarySubsetSum T s) + H b)) = -(binaryEmbed s ᵥ* A) + c + H b by abel]
  rw [body_formula,body_formula,abs_sub_comm]
  apply PlantedMasks.uniform_bound
  intro B
  unfold trial
  rw [← add_assoc (binaryEmbed s ᵥ* B)]
  exact (abs_probOutput_toReal_sub_le_tvDist _ _).trans
    (Affine.Lossy.flood _ _ _ _ _ hb (fun y ↦ D (save (B,y))))

noncomputable def projected (hk : ScaleOK) (D : offer) (Z : Move) (H : H₀) : J₀ :=
  fun T z s ↦ score (shiftedView k hk s (Z s + (rows k H T,H z))) D

theorem project (hk : ScaleOK) {ε : ℝ} (ht : Transfer k hk a ε)
    (D : offer) (hd : Mixture S D a) (Z : Move) (H : H₀)
    (hb : ∀ b c, (mag (H (lowBits k r b) c)).natAbs ≤ GSWOneCircular.weight k) (s : Ks) :
    |score (translated k s (Z s)) D -
      correlated (lowBits k r) (projected k hk D Z H) s| ≤ penalty k + ε := by
  let v := score (translated k s (Z s)) D
  suffices |(𝔼 _ : Tmat, 𝔼 _ : im, v) -
      correlated (lowBits k r) (projected k hk D Z H) s| ≤ penalty k + ε by
    simpa only [Finset.expect_const Finset.univ_nonempty] using this
  refine uniform_average _ _ fun T ↦ uniform_average _ _ fun b ↦ ?_
  exact (abs_sub_le _ _ _).trans
    (add_le_add (perturb k D s (Z s) H T _ (hb b)) (ht s _ D hd))

theorem same (hk : ScaleOK) (D : offer) (Z Z' : Move) (H : H₀) (s : Ks)
    (h : ∃ z, Z' s = Z s + (0,H z)) :
    independentMean (projected k hk D Z' H) s =
      independentMean (projected k hk D Z H) s := by
  obtain ⟨z,hz⟩ := h
  refine Finset.expect_congr rfl fun T _ ↦ ?_
  apply Fintype.expect_equiv (Equiv.addLeft z)
  intro t
  simp only [projected,hz,add_assoc,Prod.mk_add_mk,zero_add,Equiv.coe_addLeft,map_add]

def Accurate (r : ℕ) (J : J₀) :=
  (𝔼 s, |correlated (lowBits k r) J s - independentMean J s|) ≤ (1/2:ℝ)^k

/-! ## Restoring the secret products one pair at a time -/

local notation "M" => count k
local notation "idx" => atRoot k
local notation "GroupN" => Finset (Fin (dimension k))
open NativeRows (change)
local notation "ListC" => Finset (Fin (count k))

def move (I : GroupN) (L : ListC) (s : Ks) : Obs :=
  ((change k I s).1,retain k I L (upperPart k I s))

noncomputable def value (I : GroupN) (D : offer) (L : ListC) :=
  𝔼 s, score (translated k s (move k I L s)) D

theorem endpoints (I : GroupN) (D : offer) :
    internalGap k I D = |value k I D Finset.univ - value k I D ∅| := by
  have he (s : Ks) : move k I ∅ s = adjust k I (record k I s) := by
    refine Prod.ext rfl ?_
    funext c
    simp [move,retain,adjust]
  have hf (s : Ks) : move k I Finset.univ s = change k I s := by
    refine Prod.ext rfl ?_
    funext c
    simp [move,retain,change]
  have hg (s : Ks) :
      observeBody k D s (body k I s + upperPart k I s) =
        score (translated k s (change k I s)) D := by
    rw [change,adjust,← translate_body,vecMul_transpose,body,proxy,mulVec_mulVec]
  simp only [internalGap,value,Finset.expect_sub_distrib,he,hf,hg,proxy_body]

theorem near (hk : ScaleOK) {ε : ℝ} (ht : Transfer k hk a ε)
    (D : offer) (hd : Mixture S D a) (I : GroupN) (L : ListC) (t : Fin M)
    (hr : r ≤ idx)
    (h : Accurate k r (projected k hk D (move k I L) (digit k hk I t))) :
    |value k I D L - 𝔼 s, independentMean
      (projected k hk D (move k I L) (digit k hk I t)) s| ≤
      penalty k + ε + (1/2:ℝ)^k := by
  let J := projected k hk D (move k I L) (digit k hk I t)
  refine (abs_sub_le _ (𝔼 s, correlated (lowBits k r) J s) _).trans (add_le_add ?_ ?_)
  · exact uniform_average _ _ (project k hk ht D hd _ _ (digit_bound k hk hr I t))
  rw [← Finset.expect_sub_distrib]
  exact (Finset.abs_expect_le _ _).trans h

/-- Only the direction for the pair being inserted needs to be tested. -/
def Good (hk : ScaleOK) (D : offer) (I : GroupN) (r : ℕ) :=
  ∀ (t : Fin M) (L : ListC), Accurate k r (projected k hk D (move k I L) (digit k hk I t))

theorem step (hk : ScaleOK) {ε : ℝ} (ht : Transfer k hk a ε)
    (D : offer) (hd : Mixture S D a) (I : GroupN) (hr : r ≤ idx)
    (h : Good k hk D I r) (L : ListC) {t : Fin M} (hi : t ∉ L) :
    |value k I D (insert t L) - value k I D L| ≤
      2 * (penalty k + ε + (1/2:ℝ)^k) := by
  have h₁ := near k hk ht D hd I (insert t L) t hr (h t _)
  have h₂ := near k hk ht D hd I L t hr (h t _)
  have he (s : Ks) := same k hk D (move k I L) (move k I (insert t L)) (digit k hk I t) s
    (by
      obtain ⟨z,hz⟩ := next_retain k hk I L s hi
      exact ⟨z,Prod.ext (add_zero _).symm hz⟩)
  simp only [he] at h₁
  rw [two_mul]
  rw [abs_sub_comm] at h₂
  exact (abs_sub_le _ _ _).trans (add_le_add h₁ h₂)

theorem total (hk : ScaleOK) {ε : ℝ} (ht : Transfer k hk a ε)
    (D : offer) (hd : Mixture S D a) (I : GroupN) (hr : r ≤ idx)
    (h : Good k hk D I r) :
    internalGap k I D ≤ (M:ℝ) * (2 * (penalty k + ε + (1/2:ℝ)^k)) := by
  have he (L : ListC) : |value k I D L - value k I D ∅| ≤
      (L.card:ℝ) * (2 * (penalty k + ε + (1/2:ℝ)^k)) := by
    induction L using Finset.induction_on with
    | empty => simp
    | @insert t L hi ih =>
      rw [Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_comm _ (1:ℝ),
        add_mul,one_mul]
      exact (abs_sub_le _ (value k I D L) _).trans
        (add_le_add (step k hk ht D hd I hr h L hi) ih)
  rw [endpoints]
  simpa only [Finset.card_univ,Fintype.card_fin] using he Finset.univ

end

end FormalProof4FHE.LWE.GSWOneCircular.NativePrivate
