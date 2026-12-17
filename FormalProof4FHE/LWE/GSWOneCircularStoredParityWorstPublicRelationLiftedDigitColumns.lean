import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitLimited

/-! # Adaptive access to entire quadratic body words -/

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

open GSWQuadraticPreimageGSW

theorem binary_column (j : Fin M) :
    ∃ w : R, ∀ s, cross k s j = 0 ∨ cross k s j = w := by
  unfold Correction.Affine.cross Layout.cross
  refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) j
  · exact ⟨0,by simp⟩
  refine ⟨-(fullLayout (native k) N).weight i,?_⟩
  intro s
  rw [Fin.addCases_right]
  cases hc : (fullLayout (native k) N).coordinate i with
  | none => simp [quadratic,hc,dotProduct,mulVec]
  | some r =>
    by_cases hd : r = encryptedIndex (native k) i
    · simp [quadratic,hc,hd,dotProduct,mulVec]
    simp [quadratic,hc,hd,dotProduct,mulVec,mul_ite]
    cases h : s (encryptedIndex (native k) i) <;> cases hr : s r <;>
      simp [binaryEmbed,h,hr]

theorem two_values (X : Batch k) (j : Fin M) :
    ∃ a b : R, ∀ s, (variant k X s).2 j = a ∨ (variant k X s).2 j = b := by
  obtain ⟨w,hw⟩ := binary_column k j
  let g (z : R) := X.2 j + -(stepSize * (((-z).val / 2^cutoff k : ℕ) : R))
  refine ⟨g 0,g w,fun s ↦ ?_⟩
  change g (cross k s j) = _ ∨ g (cross k s j) = _
  rcases hw s with h|h <;> simp [h]

/-- The tree can be chosen separately for each common batch. Each query returns
the entire word. The next index may depend on all earlier replies. -/
inductive Reads (X : Batch k) : ℕ → (Secret k → Secret k) → Prop where
  | leaf (d : ℕ) (v : Secret k) : Reads X d (fun _ ↦ v)
  | query {d : ℕ} (j : Fin M) (next : R → Secret k → Secret k)
      (children : ∀ z, Reads X d (next z)) :
      Reads X (d+1) (fun s ↦ next ((variant k X s).2 j) s)

theorem encode_reads (X : Batch k) {d : ℕ} {f : Secret k → Secret k}
    (h : Reads k X d f) :
    ∃ code : Secret k → (Fin d → Bool), ∀ s t, code s = code t → f s = f t := by
  induction h with
  | leaf d v => exact ⟨fun _ _ ↦ false,fun _ _ _ ↦ rfl⟩
  | @query d j next _ ih =>
    choose code hc using ih
    obtain ⟨a,b,hab⟩ := two_values k X j
    let val (s : Secret k) := (variant k X s).2 j
    refine ⟨fun s ↦ Fin.cons (decide (val s = a)) (code (val s) s),?_⟩
    intro s t he
    have hh : decide (val s = a) = decide (val t = a) := congrFun he 0
    have hs : val s = a ∨ val s = b := hab s
    have ht : val t = a ∨ val t = b := hab t
    have hv : val s = val t := by grind
    have tail : code (val s) s = code (val t) t := by
      funext i
      simpa only [Fin.cons_succ] using congrFun he i.succ
    change next (val s) s = next (val t) t
    rw [hv] at tail ⊢
    exact hc _ _ _ tail

def FewWords (G : Algorithm k) :=
  ∀ X : Batch k, Reads k X (allowance k) (fun s ↦ result k G (variant k X s))

theorem few_words_secure (hl : Hard size) (B : Polynomial ℕ) (F : ∀ j, Algorithm j)
    (hf : ∀ j, FitsAll j (F j) (B.eval j))
    (h : ∀ᶠ j in Filter.atTop, FewWords j (F j)) :
    negligible (fun j ↦ ENNReal.ofReal (success j (F j))) := by
  apply limited_secure hl B F hf
  filter_upwards [h] with j hj
  exact fun X ↦ encode_reads j X (hj X)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse
