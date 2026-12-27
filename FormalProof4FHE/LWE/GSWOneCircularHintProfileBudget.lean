import FormalProof4FHE.LWE.GSWOneCircularHintProfileEstimate

/-! # Rank budgets for compressed auxiliary observations -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.HintProfile
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Mini.Remix (atRoot)
open RowAverages (profile deviation part)
open ResponseRank (translates)
open Extrapolate (score)

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
  (observe blank difference)
open NativeHints (observeBody)
open RowShiftRank (phase)
open NativeAux (decision compressedView)

/-! ## Rank budgets for arbitrary secret-dependent hints -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Half" => (1/2:ℝ)^k
local notation "offer" => ViewObserver k

variable {J : Type} [Fintype J]
local notation "C" => (Fintype.card J : ℝ)

theorem small (a : Ks → J) (d : J → offer) (v : Ks → Ks) (hn : 2*k ≤ N)
    (hr : C * selectedRank k (d ∘ a) ≤ 2^(N-2*k)) :
    (𝔼 s, difference k (d (a s)) s (v s)) ≤ Half := by
  apply le_of_sq_le_sq _ (by positivity)
  refine (messages k a d v).trans ?_
  rw [div_le_iff₀ (by positivity),div_pow,one_pow,div_pow,one_pow,one_div,← pow_mul,
    mul_comm k 2,inv_mul_eq_div]
  refine hr.trans ?_
  rw [le_div_iff₀ (by positivity),← pow_add,Nat.sub_add_cancel hn]

theorem pointwise (a : Ks → J) (d : J → offer) {l : ℕ} (hc : Fintype.card J ≤ 2^l)
    (hn : l + 2*k ≤ N) (hr : ∀ j s, rankAt k (d j) s ≤ 2^(N-(l+2*k))) :
    C * selectedRank k (d ∘ a) ≤ 2^(N-2*k) := by
  have hh : C ≤ 2^l := by exact_mod_cast hc
  have he : selectedRank k (d ∘ a) ≤ 2^(N-(l+2*k)) :=
    Finset.expect_le Finset.univ_nonempty fun s _ ↦ hr _ s
  refine (mul_le_mul hh he (selected_nonneg k _) (by positivity)).trans ?_
  rw [← pow_add,show l + (N-(l+2*k)) = N-2*k by omega]

theorem branch (a : Ks → J) (d : J → offer) {l : ℕ} (hc : Fintype.card J ≤ 2^l)
    (hn : 2*l + 2*k ≤ N) (hr : ∀ j, RowShiftRank.rank k (d j) ≤ 2^(N-(2*l+2*k))) :
    C * selectedRank k (d ∘ a) ≤ 2^(N-2*k) := by
  have hh : C ≤ 2^l := by exact_mod_cast hc
  have he : selectedRank k (d ∘ a) ≤ C * 2^(N-(2*l+2*k)) :=
    select a (fun j ↦ rankAt k (d j)) (fun j ↦ rank_nonneg k (d j)) hr
  refine (mul_le_mul hh he (selected_nonneg k _) (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh (by positivity))
    (by positivity)).trans ?_
  rw [← pow_add,← pow_add,show l+(l+(N-(2*l+2*k))) = N-2*k by omega]

end

/-! ## Charging the number of possible compressed first observations -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Half" => (1/2:ℝ)^k
local notation "Obs" => HelperEntropy.Observation k
local notation "idx" => atRoot k
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)

local notation "O" => StoredParity.Circuit.View k
local notation "im" => HelperEntropy.Image k
local notation "bits" => NativeAux.bits k
local notation "reader" => NativeAux.Observer k

def Fits (d : reader) :=
  ∀ (a : Ks → im) (u : im → O),
    (Fintype.card (im) : ℝ) * selectedRank k (fun s ↦ d (u (a s))) ≤ 2^(N-2*k)

theorem space : ∀ᶠ i in atTop, 2 * NativeAux.bits i + 2*i ≤ dimension i := by
  filter_upwards [HelperEntropy.half_space] with i hi
  unfold NativeAux.bits
  rw [dim_formula i]
  omega

theorem of_pointwise (d : reader) (hn : bits + 2*k ≤ N)
    (h : ∀ y s, rankAt k (d y) s ≤ 2^(N-(bits+2*k))) : Fits k d := by
  intro a u
  exact pointwise k a (fun j ↦ d (u j)) (NativeAux.image_card k).le hn (fun _ ↦ h _)

theorem of_branch (d : reader) (hn : 2*bits + 2*k ≤ N)
    (h : ∀ y, RowShiftRank.rank k (d y) ≤ 2^(N-(2*bits+2*k))) : Fits k d := by
  intro a u
  exact branch k a (fun j ↦ d (u j)) (NativeAux.image_card k).le hn (fun _ ↦ h _)

theorem simulated (hk : idx ≤ k) (hn : 2*k ≤ N) (z : Obs) (d : reader) (h : Fits k d) :
    (𝔼 s, decision k d s (compressedView k hk s z)) ≤ Half := by
  refine (Finset.expect_le_expect fun s _ ↦ NativeAux.draw_decision k hk d s z).trans ?_
  rw [← HelperEntropy.exchange]
  conv_rhs => rw [← expectation_const (NativeAux.draw k hk) Half]
  apply Mini.Remix.Roll.Wet.supported
  intro Z hZ
  obtain ⟨a,u,hu⟩ := NativeAux.draw_short k hk Z hZ
  let V := fun j ↦ save (u j + z)
  simp only [hu]
  exact small k a (fun j ↦ d (V j)) id hn (h a V)

end

end FormalProof4FHE.LWE.GSWOneCircular.HintProfile
