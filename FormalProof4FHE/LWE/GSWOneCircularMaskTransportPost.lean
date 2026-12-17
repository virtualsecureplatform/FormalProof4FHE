import FormalProof4FHE.LWE.GSWOneCircularMaskTransportFlood

/-! # Post-update flooding for the full stored observer -/

open OracleComp Matrix
open scoped FormalProof4FHE BigOperators ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Mask.Transport.Flood
open Restriction Prediction GSWSelfKey GSWSampling Tangent Extrapolate
  GSWStoredSecurityView GSWMixedStoredView

variable {q d n N : ℕ} [NeZero q] (g : GSWGadget.Parameters q) (p : ℕ)
  (χ : ProbComp (ZMod q)) (R rounds : ℕ) (D : Observer g n p) (e : Block.Pool.LayoutAt d n)
local notation "M" => errorCount g n p
local notation "W" => Outside g p d n
local notation "η" => UniformInterval.sample q R rounds

def post : Observer g n p := fun v ↦
  NoiseFlooding.reduction η (liftObserver g n p D) (readView g (maskingView g v))

theorem commute (z : W) :
    observe g p (post g p R rounds D) e z = NoiseFlooding.reduction η (observe g p D e z) := by
  funext X
  simp only [observe, post, liftObserver, readView_storeTranscript, NoiseFlooding.reduction,
    NoiseFlooding.flood, bind_assoc, pure_bind, add_right_comm X.2]

noncomputable def changeOfScore (z : W) (a : Bits d) (H : Update q d M) :=
  score (H.clean R rounds a) (observe g p D e z) -
    score (Twin.fixed η M a) (observe g p D e z)

theorem pointwise {E B : ℕ} (z : W) (a : Bits d) (H : Update q d M) (h : H.Small E B)
    (hχ : ∀ x ∈ support χ, (LatticeCrypto.centeredRepr x).natAbs ≤ E) :
    |changeOfScore g p R rounds D e z a H -
      gain g p χ (post g p R rounds D) e z a H.perm| ≤
        Reduction.loss M R rounds B + Reduction.loss M R rounds E := by
  rw [changeOfScore, gain, move, commute, sub_sub_sub_comm]
  exact (abs_sub _ _).trans (add_le_add (H.comparison χ R rounds h hχ a _)
    (Update.baseline χ R rounds hχ a _))

variable (C : Fin N → Outside g p d n → Update q d (errorCount g n p))
  (i : Outside g p d n → Bits d → Fin N)

noncomputable def selected :=
  𝔼 z, 𝔼 a, changeOfScore g p R rounds D e z a (C (i z a) z)

noncomputable def measured :=
  𝔼 z, 𝔼 a, gain g p χ (post g p R rounds D) e z a (C (i z a) z).perm

theorem distance {E B : ℕ} (h : ∀ j z, (C j z).Small E B)
    (hχ : ∀ x ∈ support χ, (LatticeCrypto.centeredRepr x).natAbs ≤ E) :
    |selected g p R rounds D e C i - measured g p χ R rounds D e C i| ≤
        Reduction.loss M R rounds B + Reduction.loss M R rounds E := by
  unfold selected measured
  simp only [← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun z _ ↦ ?_)
  exact (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun a _ ↦
    pointwise g p χ R rounds D e z a _ (h _ _) hχ)

variable [NeZero N]

theorem square :
    (measured g p χ R rounds D e C i)^2 ≤
      16 * (N:ℝ) * LearningWithErrors.realAdvantage (binary d (M+M) χ)
        (pooled g p (post g p R rounds D) e (fun j ↦ updatePlan g p (C j))) := by
  refine le_trans ?_ (select_bound g p χ (post g p R rounds D) e
    (fun j ↦ updatePlan g p (C j)) i)
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) ((Finset.abs_expect_le _ _).trans
    (Finset.expect_le_expect fun _ _ ↦ Finset.abs_expect_le _ _)) _

end FormalProof4FHE.LWE.GSWOneCircular.Mask.Transport.Flood
