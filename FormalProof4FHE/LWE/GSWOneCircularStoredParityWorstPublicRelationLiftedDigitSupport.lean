import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitColumns

/-! # Fresh support of the compressed high-digit experiment -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic (Has)
open PublicRelation.ErrorBits (parity parity_val)
open Correction.Affine (Secret Body)
open Correction.Affine.Digits (active shift payoff rate endpoint)
open Sum (inl inr)
variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "W" => width k
local notation "freshKey" => fixedRealView (p := pub) (native k) (fresh k)

open Disclosure.Selective.Counts
open Triangle.FreeMask.Extract (size)
open FormalProof4FHE.BlockBinary (matrixErrorSampler)
open Correction.Affine (cross)
open Correction.Affine.Rigidity.Public (swap)
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval)
local notation "AType" => Matrix (Fin N) (Fin M) R
local notation "HType" => Matrix (Fin (size k)) (Fin M) R
local notation "sig" => StoredParity.signal (native k) (publicSamples k)
local notation "err" => ProbComp.sampleIID (count k) (fresh k)
local notation "stepSize" => (2 : ZMod (modulus k)) ^ cutoff k
local notation "secrets" => ($ᵗ Secret k)
local notation "Z" => matrixErrorSampler N M (RecursiveQuadraticParameters.narrow k)

open Correction.Affine.Lossy (noise flood negligible_noise)
local notation "slope" => Prod.fst (Correction.Affine.genuine k)

theorem support_mono {α : Type} [Fintype α] (P : ProbComp α) {f g : α → ℝ}
    (h : ∀ x ∈ support P, f x ≤ g x) : expectation P f ≤ expectation P g := by
  unfold expectation
  apply Finset.sum_le_sum
  intro x _
  by_cases hx : x ∈ support P
  · exact mul_le_mul_of_nonneg_left (h x hx) ENNReal.toReal_nonneg
  simp [probOutput_eq_zero_of_not_mem_support hx]

theorem on_support (s : Secret k) (A : AType) (e : Body k) (he : e ∈ support err) :
    (A,binaryEmbed s ᵥ* A + sig s + e) ∈ support (freshKey s) := by
  simp only [fixedRealView,GSWBinaryRandomization.realView,mem_support_bind_iff,
    support_pure,Set.mem_singleton_iff]
  exact ⟨A,by simp,e,he,rfl⟩

noncomputable def outside (s : Secret k) (A : AType) (b : Body k) : ℝ :=
  if (A,b) ∈ support (freshKey s) then 0 else 1

theorem move (s : Secret k) (A : AType) (b v : Body k) (r : ℕ)
    (hv : ∀ i, (LatticeCrypto.centeredRepr (v i)).natAbs ≤ r) :
    (expectation err fun e ↦ outside k s A (b + e)) ≤
      Reduction.loss M (wideRadius k) (retries k) r +
      expectation err fun e ↦ outside k s A (b + v + e) := by
  let K : Body k → ProbComp Bool := fun y ↦ pure (decide ((A,y) ∉ support (freshKey s)))
  have ht := (abs_probOutput_toReal_sub_le_tvDist _ _).trans
    (flood (wideRadius k) (retries k) r b v hv K)
  rw [abs_sub_comm] at ht
  simp only [PartialSearch.event,K,output,decide_eq_true_eq,ite_not] at ht
  exact sub_le_iff_le_add.mp ((le_abs_self _).trans ht)

noncomputable def loss := overhead M k + noise k

theorem loss_negligible : negligible (fun j ↦ ENNReal.ofReal (loss j)) :=
  negligible_ofReal_add native_overhead_negligible negligible_noise



def drawBatch (H : HType) (C : Seed k) (E : AType) (s : Secret k) (e : Body k) : Batch k :=
  variant k (setup k H C E e (counts k C s)) s

theorem sample_eq (H : HType) (C : Seed k) (E : AType) (s : Secret k) (e : Body k) :
    drawBatch k H C E s e = (embedRows k C * H + E - slope,
      liftRecord k (counts k C s) ᵥ* H + residual k s + e) := by
  unfold drawBatch variant setup
  simp only [add_right_comm _ e]

set_option maxHeartbeats 600000 in
theorem unsupported (H : HType) (C : Seed k) (E : AType) (he : E ∈ support Z) (s : Secret k) :
    (expectation err fun e ↦ if drawBatch k H C E s e ∈ support (freshKey s)
      then (0:ℝ) else 1) ≤ loss k := by
  let A := embedRows k C * H + E - slope
  let b := liftRecord k (counts k C s) ᵥ* H + residual k s
  have ha := move k s A b (discarded k s) _ (discarded_small k s)
  have hb := move k s A (b + discarded k s) (binaryEmbed s ᵥ* E) _
    (Correction.Affine.Lossy.small k s E he)
  have hc : b + discarded k s + binaryEmbed s ᵥ* E = binaryEmbed s ᵥ* A + sig s := by
    unfold A b
    rw [decompose,vecMul_sub,vecMul_add,← vecMul_vecMul,counts_eq]
    abel
  rw [hc] at hb
  have hz : (expectation err fun e ↦ outside k s A (binaryEmbed s ᵥ* A + sig s + e)) ≤ 0 := by
    rw [← expectation_const err (0:ℝ)]
    apply support_mono
    intro e hm
    simp only [outside,ite_eq_left (on_support k s A e hm),le_refl]
  have hd : Reduction.loss M (wideRadius k) (retries k) (2^cutoff k) ≤ overhead M k := by
    unfold overhead Reduction.loss
    have h : 2 ^ cutoff k ≤ narrowPrecision k + GSWOneCircular.weight k := Nat.le_add_left _ _
    gcongr
  simp only [sample_eq]
  exact ha.trans (add_le_add hd (hb.trans ((add_le_add le_rfl hz).trans_eq (add_zero _))))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse
