import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitNecessary

/-! # A bit bound with all public samples fixed -/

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

open Correction.Affine.Rigidity.Public.Rows.Projection (raw)
variable (G : Algorithm k)

def variant (X : Batch k) (s : Secret k) : Batch k := (X.1,X.2 + residual k s)

theorem fixed_body (X : Batch k) (s : Secret k) (i : Fin M) (hi : active k i = false) :
    (variant k X s).2 i = X.2 i := by
  simp [variant,inactive k s i hi]

theorem fixed_public (X : Batch k) (s : Secret k) (i : Fin pub) :
    (variant k X s).2 (publicColumn (native k) (n := N) i) =
      X.2 (publicColumn (native k) (n := N) i) :=
  fixed_body k X s _ (Correction.Affine.Digits.public_untouched k i)

def setup (H : HType) (C : Seed k) (E : AType) (e : Body k) (u : Record k) : Batch k :=
  (embedRows k C * H + E - (Correction.Affine.genuine k).1,liftRecord k u ᵥ* H + e)

theorem points_iff (H : HType) (C : Seed k) (E : AType) (e : Body k) (u : Record k)
    (s : Secret k) :
    s ∈ points k (reader k G) C (base k H C E e) u ↔ counts k C s = u ∧
      result k G (variant k (setup k H C E e u) s) = s := by
  simp only [points,Finset.mem_filter,Finset.mem_univ,true_and,base,aligned_save]
  simp only [reader,encode,raw,readView_storeTranscript,result,variant,setup]

/-- Only the parity response has to factor through this many bits.
The encoding may depend on the common batch, including all public rows. -/
def LimitedBits (b : ℕ) : Prop :=
  ∀ X : Batch k, ∃ code : Secret k → (Fin b → Bool), ∀ s t, code s = code t →
    result k G (variant k X s) = result k G (variant k X t)

theorem few_points {b : ℕ} (h : LimitedBits k G b) (H : HType) (C : Seed k)
    (E : AType) (e : Body k) (u : Record k) :
    (points k (reader k G) C (base k H C E e) u).card ≤ 2^b := by
  obtain ⟨code,hc⟩ := h (setup k H C E e u)
  let S := points k (reader k G) C (base k H C E e) u
  have hi : Set.InjOn code S := by
    intro s hs t ht he
    have hst := hc s t he
    rw [((points_iff k G H C E e u s).mp hs).2,
        ((points_iff k G H C E e u t).mp ht).2] at hst
    exact hst
  rw [← Finset.card_image_of_injOn hi]
  simpa only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] using
    (Finset.card_le_univ (S.image code))

def allowance := N - (Disclosure.Selective.Counts.charge k + k)

theorem no_clusters (h : LimitedBits k G (allowance k)) :
    clusters k (reader k G) = 0 := by
  have hz (H : HType) (C : Seed k) (E : AType) (e : Body k) (s : Secret k) :
      ¬threshold k < (points k (reader k G) C (base k H C E e) (counts k C s)).card :=
    Nat.not_lt.mpr (few_points k G h H C E e _)
  simp only [clusters,integrate,dense,hz,and_false,ite_false,expectation_const]

theorem limited_secure (hl : Hard size) (B : Polynomial ℕ) (F : ∀ j, Algorithm j)
    (hf : ∀ j, FitsAll j (F j) (B.eval j))
    (h : ∀ᶠ j in Filter.atTop, LimitedBits j (F j) (allowance j)) :
    negligible (fun j ↦ ENNReal.ofReal (success j (F j))) := by
  by_contra hn
  apply necessary hl B F hf hn
  refine negligible_of_eventuallyLE ?_ negligible_zero
  filter_upwards [h] with j hj
  simp [no_clusters j _ hj]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse
