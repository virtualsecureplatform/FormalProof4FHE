import FormalProof4FHE.LWE.GSWOneCircularDisplacedRankSeparation
import FormalProof4FHE.LWE.GSWOneCircularNativeConditionalSecurity

/-! # Secret-dependent observers of low rank under binary LWE -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.AdviceRank

open GSWSelfKey Prediction GSWSampling Security GSWStoredSecurityView
open RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit (Small Hard Mixture)
open StoredParity.Circuit
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank observe_blank)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot smaller)
open HelperEntropy (remaining)
open NativeSpan (mass weighted applyRow matrix_kernel entry center)
open Extrapolate (score)
open BoundedMoment

/-! ## A mean absolute diagonal from a bound on each squared column -/

section

variable {I : Type} [Fintype I] [Nonempty I]

omit [Nonempty I] in
theorem absolute (A : I → I → ℝ) :
    mass (fun i j ↦ |A i j|) = mass A := by simp only [mass,sq_abs]

/-- The dimension cost multiplies only a statistical estimate for the
centered columns. The entries need not have either sign. -/
theorem diagonal (R B : I → I → ℝ) (h : ∀ i, B i i = applyRow R i (B i))
    {δ : ℝ} (he : ∀ j, (∑ i, B i j ^ 2) ≤ δ) :
    (𝔼 i, |B i i|)^2 ≤ mass R * δ / Fintype.card I := by
  have hs : (∑ i, |B i i|) ≤
      ∑ i, applyRow (fun x y ↦ |R x y|) i (fun j ↦ |B i j|) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [h i]
    simpa only [applyRow,abs_mul] using
      Finset.abs_sum_le_sum_abs (fun j ↦ R i j * B i j) Finset.univ
  have ha := weighted (fun i j ↦ |R i j|) (fun i j ↦ |B i j|)
  rw [absolute,absolute] at ha
  have hb : mass B ≤ (Fintype.card I:ℝ) * δ := by
    rw [mass,Finset.sum_comm]
    simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.univ) (fun j _ ↦ he j)
  rw [Fintype.expect_eq_sum_div_card,div_pow]
  refine (div_le_div_of_nonneg_right (((pow_le_pow_left₀ (by positivity) hs 2).trans ha).trans
    (mul_le_mul_of_nonneg_left hb (by unfold mass; positivity))) (by positivity)).trans ?_
  have hp : (0:ℝ) < Fintype.card I := by positivity
  exact le_of_eq (by field_simp)

end

/-! ## Low rank after compression for secret-dependent tests -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "K" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "cardS" => (Fintype.card (Bits (dimension k)) : ℝ)
local notation "classK" => Bits (dimension k) → ViewObserver k
local notation "kernel" => Bits (dimension k) → Bits (dimension k) → ℝ
local notation "save" => storeTranscript (native k) (n := dimension k) (p := publicSamples k)
local notation "free" => blank k
local notation "quota" => NativeHints.budget k
local notation "tax" => NativeHints.loss k

open NativeSpan (entry_eq mean_apply column_energy)
open NativeAux (draw)

/-- Each secret chooses a stored observer. The rank is taken on all
raw observations, before masking or drawing a secret. -/
noncomputable def table (D : classK) : Matrix Obs K ℝ :=
  Matrix.of fun X s ↦ Pr[= true | D s (save X)].toReal

def Reproduces (D : classK) (R : kernel) :=
  ∀ X t, table k D X t = applyRow R t (table k D X)

theorem project_entry (hk : atRoot k ≤ k) (D : classK) (R : kernel)
    (hr : Reproduces k D R) (s t : K) :
    entry k hk (D t) s free = applyRow R t (fun u ↦ entry k hk (D u) s free) := by
  let Z := stamp (native k) (publicSamples k) free
  simp only [entry_eq]
  change expectation (draw k hk) (fun F ↦ table k D (F s + Z) t) =
    applyRow R t fun u ↦ expectation (draw k hk) (fun F ↦ table k D (F s + Z) u)
  rw [mean_apply R t (fun F : K → Obs ↦ table k D (F s + Z)) (draw k hk)]
  exact congrArg (expectation _) (funext fun F ↦ hr _ _)

noncomputable def matrix (hk : atRoot k ≤ k) (D : classK) (s t : K) :=
  center k hk (D t) s free

theorem project_center (hk : atRoot k ≤ k) (D : classK) (R : kernel)
    (hr : Reproduces k D R) (s t : K) :
    matrix k hk D s t = applyRow R t (matrix k hk D s) := by
  have hd : applyRow R t (matrix k hk D s) =
      applyRow R t (fun u ↦ entry k hk (D u) s free) -
        𝔼 i, applyRow R t (fun u ↦ entry k hk (D u) i free) := by
    simp only [applyRow,matrix,center,mul_sub,Finset.sum_sub_distrib,Finset.mul_expect,
      Finset.expect_sum_comm]
  rw [hd]
  simp only [← project_entry k hk D R hr]
  rfl

theorem statistical (hk : atRoot k ≤ k) (h : (k+1)^5 ≤ remaining k) (D : classK)
    (hr : (table k D).rank ≤ quota) :
    (𝔼 s, |matrix k hk D s s|) ≤ tax := by
  obtain ⟨R,hm,hR⟩ := matrix_kernel (table k D)
  have hx : mass R ≤ (quota:ℝ) := hm.le.trans (Nat.cast_le.mpr hr)
  have he := diagonal R (matrix k hk D) (fun s ↦ project_center k hk D _ hR s s)
    (fun t ↦ column_energy k hk (D t) free)
  have hn : cardS = (2:ℝ)^N := by simp [Bits]
  rw [hn] at he
  apply Real.le_sqrt (Finset.expect_nonneg fun _ _ ↦ abs_nonneg _) (by positivity) |>.mpr
  exact he.trans ((div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg _)) (by positivity)).trans
      (NativeHints.budget_le k h))

end

/-! ## An exponential rank threshold for secret-dependent observers -/

section

variable (k : ℕ)
local notation "K" => Bits (dimension k)
local notation "S" => StoredParity.Circuit.wires k
local notation "classK" => Bits (dimension k) → ViewObserver k
local notation "free" => blank k
local notation "idealView" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "offer" => ViewObserver k
local notation "quota" => NativeHints.budget k
local notation "tax" => NativeHints.loss k

/-- The advice can change the whole circuit as a function of the secret. -/
noncomputable def gap (D : classK) :=
  𝔼 s, |observe k (D s) s free - score idealView (D s)|

theorem actual (hk : atRoot k ≤ k) {b : ℕ} {ε : ℝ}
    (hx : NativeRounds.Transfer k hk b ε) (D : classK) (hd : ∀ s, Mixture S (D s) b) :
    (𝔼 s, |observe k (D s) s free - entry k hk (D s) s free|) ≤ ε := by
  simp_rw [NativeHints.as_message]
  exact hx (fun _ ↦ stamp (native k) (publicSamples k) free) D hd

theorem finite (hk : atRoot k ≤ k) (h : (k+1)^5 ≤ remaining k) {b : ℕ} {ε δ : ℝ}
    (hx : NativeRounds.Transfer k hk b ε)
    (hv : ∀ d : offer, Mixture S d b → ∀ t,
      (𝔼 s, |observe k d s t - score idealView d|) ≤ δ)
    (D : classK) (hd : ∀ s, Mixture S (D s) b) (hr : (table k D).rank ≤ quota) :
    gap k D ≤ ε + (tax + (ε + δ)) := by
  have hb (s : K) := NativeSpan.mean_error k hk hx (D s) (hd s) (hv _ (hd s)) free
  have hm := Finset.expect_le Finset.univ_nonempty (fun s _ ↦ hb s)
  refine le_trans ?_ (add_le_add (actual k hk hx D hd) (add_le_add (statistical k hk h D hr) hm))
  simp only [gap,← Finset.expect_add_distrib]
  exact Finset.expect_le_expect fun s _ ↦
    (abs_sub_le _ _ _).trans (add_le_add le_rfl (abs_sub_le _ _ _))

/-- Uniform over families of bounded circuits. There is no factor
depending on the rank in front of the ordinary LWE error. -/
def Bound (b : ℕ) (ε : ℝ) :=
  ∀ D : classK, (∀ s, Mixture S (D s) b) → (table k D).rank ≤ quota → gap k D ≤ ε

theorem security (hl : Hard dimension) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, 0 ≤ ε i ∧ Bound i (P.eval i) (ε i) := by
  obtain ⟨ε,he,hx⟩ := NativeAux.transfer hl P
  obtain ⟨δ,hδ,hv⟩ := NativeSpan.uniform_labels hl P
  refine ⟨fun i ↦ max (ε i + (NativeHints.loss i + (ε i + δ i))) 0,?_,?_⟩
  · simpa using negligible_ofReal_add he
      (negligible_ofReal_add NativeHints.loss_small (negligible_ofReal_add he hδ))
  filter_upwards [smaller,HelperEntropy.space,hx,hv] with i hi hs ht hu
  refine ⟨le_max_right _ _,fun D hd hr ↦ ?_⟩
  exact (finite i hi hs (ht hi) hu D hd hr).trans (le_max_left _ _)

end

end FormalProof4FHE.LWE.GSWOneCircular.AdviceRank
