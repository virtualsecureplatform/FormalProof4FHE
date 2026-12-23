import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeBoxRoots

/-! # Bounding the number of roots without a full family of extensions -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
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

open Disclosure.Selective
open Correction.Affine.Rigidity.Public.Rows.Projection (depth)
open Correction.Affine.Lossy (noise)
open LeftoverHash
local notation "D" => size k
local notation "CType" => Matrix (Fin N) (Fin D) R
local notation "Y" => Fin D → R
local notation "Key" => CType × (Fin D → R)
local notation "allCols" => (fun _ : Fin M ↦ true)
local notation "L" => Prod.fst (Correction.Affine.genuine k)
attribute [local instance] response_dim



local notation "Q" => (Fintype.card (Y) : ℝ)
local notation "matrices" => ($ᵗ CType)
local notation "Label" => Fin (capacity k)


local notation "SpaceV" => EuclideanSpace ℝ (Secret k)
local notation "Dcard" => (Fintype.card (Secret k) : ℝ)

open Triangle.FreeMask.Extract.Row (pivot change undo act inverse adjacent)
local notation "targets" => ($ᵗ (Fin D → R))

open Correction.Affine.Digits.Feedback (Plan delta)
open FormalProof4FHE.BlockBinary

open Correction.Affine.Digits.Feedback (step)
open Filter
local notation "Blocks" => List (Finset (Fin N))
local notation "BitsN" => Secret k
local notation "allCount" => Fintype.card (Secret k)
variable (B : Finset (Fin (dimension k)))

def boxRoom (r : ℕ) : ℕ → Blocks → Prop
  | _, [] => True
  | a, A :: rest => a+r+2 ≤ A.card ∧ boxRoom r (2*a+1) rest

theorem room_of_width (r a : ℕ) (bs : Blocks)
    (h : ∀ A ∈ bs, 2^bs.length * (a+1) + r ≤ A.card) : boxRoom k r a bs := by
  induction bs generalizing a with
  | nil => trivial
  | cons A rest ih =>
    simp only [List.length_cons,pow_succ] at h
    rw [boxRoom]
    constructor
    · have hh := h A List.mem_cons_self
      have hp : 1 ≤ 2^rest.length := Nat.one_le_pow _ _ (by decide)
      nlinarith
    apply ih
    intro U' hu
    refine le_trans ?_ (h U' (List.mem_cons_of_mem _ hu))
    exact le_of_eq (by ring)

theorem poor_bound (r a : ℕ) (bs : Blocks) (h : boxRoom k r a bs)
    (S : Finset (Secret k)) :
    (poorRoots k r bs S).card * 2^a ≤ allCount := by
  induction bs generalizing a S with
  | nil =>
    have hz : poorRoots k r [] S = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro s hs
      obtain ⟨hs,hn⟩ := Finset.mem_filter.mp hs
      rw [richBox] at hn
      exact hn hs
    simp [hz]
  | cons A rest ih =>
    rw [boxRoom] at h
    let F := poorRoots k r (A :: rest) S
    have hx (w : ↥A → Bool) :
        ((poorRoots k r rest (overlapSet k A S w)).card:ℝ) ≤
          Dcard / (2*((2:ℝ)^a)^2) := by
      apply (le_div_iff₀ (by positivity)).mpr
      rw [← pow_mul,mul_comm (2:ℝ) _,← pow_succ,Nat.mul_comm a 2]
      exact_mod_cast ih _ h.2 (overlapSet k A S w)
    have he : (∑ w, ((overlapSet k A F w).card:ℝ)) ≤
        (2:ℝ)^A.card * (Dcard / (2*((2:ℝ)^a)^2)) + (F.card:ℝ) * 2^(r+1) := by
      have hc (w : ↥A → Bool) : ((overlapSet k A F w).card:ℝ) ≤
          Dcard / (2*((2:ℝ)^a)^2) + ((F.filter
            (richBox k r rest (overlapSet k A S w))).card:ℝ) := by
        refine le_trans ?_ (add_le_add (hx w) le_rfl)
        exact_mod_cast poor_split k A r rest S w
      refine (Finset.sum_le_sum (s := Finset.univ) (fun w _ ↦ hc w)).trans ?_
      rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
        Fintype.card_fun,Fintype.card_coe,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat]
      exact add_le_add le_rfl (by exact_mod_cast poor_sum k A r rest S)
    have hb : (2:ℝ)*2^a*2^(r+1) ≤ (2:ℝ)^A.card := by
      rw [← pow_succ',← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have ht := poor_arithmetic F.card Dcard ((2:ℝ)^a) _ _ (by positivity)
      (by positivity) (by positivity) hb
      ((overlap_pairs k A F).trans (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)))
    exact_mod_cast ht

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
