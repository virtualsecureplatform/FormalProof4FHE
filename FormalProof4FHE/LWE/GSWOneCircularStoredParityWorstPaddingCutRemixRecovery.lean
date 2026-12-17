import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutRemixCharge

/-! # Correctness with correlated errors from binary sums -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate
open Tangent.Clique.Direct.Flip.Original (size size_eq)

variable (k : ℕ)
local notation "N" => dimension k
open Disclosure.Selective.Counts (radixSize)
local notation "D" => radixSize k
local notation "Z" => ZMod (radixSize k)
local notation "T" => ZMod (radixSize k * radixSize k)
local notation "w" => (width k - cutoff k)
local notation "ww" => (w+w)
local notation "r₀" => publicSamples k
local notation "Tbl" => Recycle.Table (Recycle.Vec (radixSize k) (dimension k)) (publicSamples k)
local notation "pub" => BatchTranscript Z N r₀
local notation "mag" => LatticeCrypto.centeredRepr
open TFHE.NoiseBounds
namespace Mini.Remix

variable {l : ℕ}
local notation "n" => dimension l
local notation "R" => ZMod (modulus l)
local notation "raw" => batch (modulus l) (dimension l) (count l) (width l)
local notation "draw" => Pair.instanceDraw (dimension l) (count l) (narrow l)
local notation "vec" => Recycle.Vec (modulus l) (dimension l)
local notation "Tape" => Recycle.Coins (count l) (publicSamples k)
local notation "Room" => LayoutFit k l (publicSamples k)
local notation "Wide" => BatchTranscript R n r₀


open IntervalCover.Circuit.Gates.Decode (unpack)

theorem cut_norm (h : Room) (x : R) :
    (mag (cut k h x)).natAbs ≤ (mag x).natAbs := by
  have he : ((mag x : ℤ) : Z) = cut k h x := by
    rw [← map_intCast (cut k h),LatticeCrypto.centeredRepr_eq_valMinAbs,ZMod.coe_valMinAbs]
  rw [← he]
  exact centeredRepr_intCast_natAbs_le _

noncomputable def feed (h : Room) (C : Tbl) (c : Tape) (F : Batch l → System k) (X : Batch l) :
    ShortInput k := (publicView k h C (Recycle.recycle X c),topBatch k (trimRows k l (F X)))

noncomputable def recover (h : Room) (C : Tbl) (c : Tape) (F : Batch l → System k)
    (g : ShortSolver k) (X : Batch l) : Secret l :=
  fun i ↦ g (feed k h C c F X) (Fin.castLE h.cols i)

theorem recover_eq (h : Room) (C : Tbl) (c : Tape) (F : Batch l → System k) (g : ShortSolver k)
    (b t : ℕ) (hb : b+N+1 ≤ t) (he : count l * narrowPrecision l ≤ t)
    (s : Secret l) (A : Pad l) (e : Fin (count l) → R)
    (hx : e ∈ support (ProbComp.sampleIID (count l) (narrow l)))
    (hg : succeeds k g t (initialMasks k h C c A))
    (hf : covers k h s (F (A,binaryEmbed s ᵥ* A + e)) b) :
    recover k h C c F g (A,binaryEmbed s ᵥ* A + e) = s := by
  have hz : g (feed k h C c F (A,binaryEmbed s ᵥ* A + e)) = liftBits k h s := by
    have hm : Recycle.recycle (A,binaryEmbed s ᵥ* A + e) c =
        Recycle.encode (binaryEmbed s) (Recycle.mix (Recycle.rows.symm A) c) (Recycle.mix e c) :=
      Recycle.encode_mix _ (Recycle.rows.symm A) e c
    rw [feed,hm,Recycle.encode,Recycle.batch,public_real]
    apply hg
    · intro j
      refine (cut_norm k h _).trans ((Recycle.mix_bound e (narrowPrecision l) ?_ c _).trans he)
      intro i
      exact narrow_support_bound l _ (TFHE.Native.KeySwitchRecovery.mem_support_mOfFn_apply
        _ _ e hx i)
    intro j
    exact (top_valid k _ _ b (trim_consistent k h s _ b hf) j).trans hb
  funext i
  rw [recover,hz,lift_at]

theorem success_bound (h : Room) (g : ShortSolver k) (b t : ℕ)
    (hb : b+N+1 ≤ t) (he : count l * narrowPrecision l ≤ t) :
    ∃ C c, ∀ F : Batch l → System k,
      success k h F b ≤ ordinary l (recover k h C c F g) + (shortRisk k g t + slackCost k l) := by
  obtain ⟨C,c,hc⟩ := choose_inputs k h g t
  refine ⟨C,c,fun F ↦ le_trans ?_ (add_le_add le_rfl hc)⟩
  rw [ordinary,Plain.score,success,← expectation_add]
  unfold expectation
  apply Finset.sum_le_sum
  rintro ⟨s,X⟩ _
  by_cases hy : (s,X) ∈ support draw
  · apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
    simp only [Pair.instanceDraw,mem_support_bind_iff,support_pure,
      Set.mem_singleton_iff,Prod.mk.injEq] at hy
    obtain ⟨s₁,_,A,_,e,hx,rfl,rfl⟩ := hy
    simp only [bad,unpack,readView_storeTranscript]
    by_cases hg : succeeds k g t (initialMasks k h C c A)
    · rw [ite_eq_left hg,add_zero]
      split
      · next hf =>
          rw [recover_eq k h C c F g b t hb he s A e hx hg hf]
          simp
      exact ENNReal.toReal_nonneg
    rw [ite_eq_right hg]
    split
    · exact le_add_of_nonneg_left ENNReal.toReal_nonneg
    positivity
  simp [probOutput_eq_zero_of_not_mem_support hy]

end Mini.Remix

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
