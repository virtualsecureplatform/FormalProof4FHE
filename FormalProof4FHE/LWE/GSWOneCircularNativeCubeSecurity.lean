import FormalProof4FHE.LWE.GSWOneCircularNativeCubeDisclosure

/-! # Fixed and growing degree bounds for the original key game -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeCube
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open HelperEntropy
open NativeHints
open NativeAux

section

open Mini.Remix (atRoot square_bound)
variable (k r : ℕ)
local notation "N" => dimension k
local notation "glen" => NativeAux.bits k

def constantFactor : ℕ := 2*36^4 + 1

def FitsDegree := 4^(r+1) * constantFactor ≤ k+1

def allowance := N / 4^(r+1) - (glen + k + 1)

theorem payload (h : FitsDegree k r) :
    (glen+k+1) * 4^(r+1) ≤ (k+1)^5 := by
  have he : glen+k+1 ≤ constantFactor * (k+1)^4 := by
    exact le_trans (by unfold NativeAux.bits; omega) (projection_le k)
  calc
    _ ≤ constantFactor * (k+1)^4 * 4^(r+1) := by gcongr
    _ = 4^(r+1) * constantFactor * (k+1)^4 := by ring
    _ ≤ (k+1) * (k+1)^4 := Nat.mul_le_mul_right _ h
    _ = _ := by ring

theorem fits_room (h : FitsDegree k r) : Room N (r+1) glen (allowance k r) k := by
  have he : glen+k+1 ≤ N / 4^(r+1) := by
    rw [Nat.le_div_iff_mul_le (by positivity),dim_formula]
    exact (payload k r h).trans (Nat.le_mul_of_pos_left _ (by decide))
  rw [Room,← mul_pow,show (2:ℕ)*2=4 by decide]
  rw [show glen+allowance k r+k+1 = N / 4^(r+1) by unfold allowance; omega]
  exact Nat.mul_div_le _ _

theorem factor_le (h : FitsDegree k r) : 4^(r+1) ≤ k+1 :=
  (Nat.le_mul_of_pos_right _ (by decide : 0 < constantFactor)).trans h

theorem allowance_leaves (h : FitsDegree k r) : (k+1)^4 ≤ allowance k r := by
  have hh : (k+1)^4 + (glen+k+1) ≤ N / 4^(r+1) := by
    rw [Nat.le_div_iff_mul_le (by positivity),dim_formula,add_mul,two_mul]
    exact Nat.add_le_add ((Nat.mul_le_mul_left _ (factor_le k r h)).trans_eq
      (pow_succ _ 4).symm) (payload k r h)
  unfold allowance
  omega

theorem fits_offset (h : FitsDegree k r) : Enough k (r+1) := by
  have hw : 2^(r+1) + 1 ≤ 4^(r+1) := by
    have ha : 2 ≤ 2^(r+1) := Nat.le_self_pow (by omega) 2
    rw [show (4:ℕ) = 2*2 by decide,mul_pow]
    nlinarith
  have he := square_bound k
  refine (hw.trans (factor_le k r h)).trans ?_
  exact le_trans (by omega : k+1 ≤ (atRoot k)^2) ((Nat.pow_le_pow_left (Nat.le_succ _) 2).trans
    (Nat.pow_le_pow_right (by omega) (show 2 ≤ 4 by decide)))

theorem fixed_degree : ∀ᶠ i in atTop, FitsDegree i r := by
  filter_upwards [eventually_ge_atTop (4^(r+1)*constantFactor)] with i hi
  exact hi.trans (Nat.le_succ _)

def growing (i : ℕ) := Nat.log 4 ((i+1)/constantFactor) - 1

theorem increasing : Tendsto growing atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [fixed_degree b] with i hi
  have hh := Nat.le_log_of_pow_le (by decide : 1 < 4)
    ((Nat.le_div_iff_mul_le (by decide : 0 < constantFactor)).mpr hi)
  unfold growing
  omega

theorem growing_fits : ∀ᶠ i in atTop, FitsDegree i (growing i) := by
  filter_upwards [fixed_degree 0] with i hi
  have hh := (Nat.le_div_iff_mul_le (by decide : 0 < constantFactor)).mpr hi
  have he := Nat.le_log_of_pow_le (by decide : 1 < 4) hh
  rw [FitsDegree,growing,Nat.sub_add_cancel he,← Nat.le_div_iff_mul_le
    (by decide : 0 < constantFactor)]
  exact Nat.pow_log_le_self _ (by norm_num at hh; omega)

end

/-! ## Security of adaptive polynomial disclosure under ordinary binary LWE -/

section

open StoredParity.Circuit
open NativeProtocol (Efficient disclosed undo)
variable (k : ℕ)
local notation "Observers" => Finset (Fin (dimension k)) → ViewObserver k

def Queries (r b : ℕ) (E : Observers) :=
  ∀ X, Tree r b (NativeBias.orbitBits k E X)

theorem queries_covered (r b : ℕ) (E : Observers) (hr : FitsDegree k r)
    (hb : b ≤ allowance k r) (he : Queries k r b E) :
    Covered k E :=
  ⟨r,allowance k r,fits_room k r hr,fits_offset k r hr,fun X ↦
    dual_mono (tree_dual (he X)) (pow_le_pow_right₀ (by norm_num) hb)⟩

theorem adaptive_secure (hl : Hard dimension) (P : Polynomial ℕ)
    (E : ∀ i, Finset (Fin (dimension i)) → ViewObserver i)
    (he : ∀ i, Efficient i (E i) (P.eval i)) (r : ℕ)
    (h : ∀ᶠ i in atTop, Queries i r (allowance i r) (E i)) :
    negligible (fun i ↦ ENNReal.ofReal (disclosed i (E i))) := by
  apply disclosure_secure hl P E he
  filter_upwards [h,fixed_degree r] with i hi hr
  exact queries_covered i r _ _ hr le_rfl hi

theorem adaptive_original (hl : Hard dimension) (P : Polynomial ℕ)
    (d : ∀ i, ViewObserver i) (hd : Small d P) (r : ℕ)
    (h : ∀ᶠ i in atTop, Queries i r (allowance i r) (undo i (d i))) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (d i))) := by
  apply original_secure hl P d hd
  filter_upwards [h,fixed_degree r] with i hi hr
  exact queries_covered i r _ _ hr le_rfl hi

theorem quadratic_original (hl : Hard dimension) (P : Polynomial ℕ)
    (d : ∀ i, ViewObserver i) (hd : Small d P)
    (h : ∀ᶠ i in atTop, Queries i 2 (dimension i / 64 - (NativeAux.bits i+i+1))
      (undo i (d i))) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (d i))) :=
  adaptive_original hl P d hd 2 h

theorem growing_secure (hl : Hard dimension) (P : Polynomial ℕ)
    (E : ∀ i, Finset (Fin (dimension i)) → ViewObserver i)
    (he : ∀ i, Efficient i (E i) (P.eval i))
    (h : ∀ᶠ i in atTop, Queries i (growing i) ((i+1)^4) (E i)) :
    negligible (fun i ↦ ENNReal.ofReal (disclosed i (E i))) := by
  apply disclosure_secure hl P E he
  filter_upwards [h,growing_fits] with i hi hr
  exact queries_covered i _ _ _ hr (allowance_leaves _ _ hr) hi

theorem growing_original (hl : Hard dimension) (P : Polynomial ℕ)
    (d : ∀ i, ViewObserver i) (hd : Small d P)
    (h : ∀ᶠ i in atTop, Queries i (growing i) ((i+1)^4) (undo i (d i))) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (d i))) := by
  apply original_secure hl P d hd
  filter_upwards [h,growing_fits] with i hi hr
  exact queries_covered i _ _ _ hr (allowance_leaves _ _ hr) hi

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeCube
