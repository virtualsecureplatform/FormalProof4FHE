import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeHiddenBranchBound

/-! # One triangular orientation works for all prefixes simultaneously -/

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

open Correction.Affine.Rigidity.Public.Rows.Projection
open LatticeCrypto TFHE.NoiseBounds
local notation "V" => Fin N → R
local notation "U" => Fin (size k - 1)
local notation "A0" => Matrix U (Fin N) R
local notation "Challenge" => A0 × (Fin N → R)
local notation "chi" => RecursiveQuadraticParameters.narrow k
local notation "smallErr" => ProbComp.sampleIID N chi
local notation "smallLWE" => binary (size k - 1) N chi
local notation "blanks" => ($ᵗ (Fin N → R))

local notation "Rtail" => (U → R)
local notation "Qt" => (Fintype.card Rtail : ℝ)
variable (T : Finset (Fin (dimension k))) (j : Fin (dimension k))

def initialBits (s : ℕ) := Finset.univ.filter fun i : Fin N ↦ i.val < s

theorem initial_card (s : ℕ) (hs : s ≤ N) : (initialBits k s).card = s := by
  let f : Fin s ↪ Fin N := ⟨fun i ↦ ⟨i.val,i.isLt.trans_le hs⟩,
    fun _ _ h ↦ Fin.ext (congrArg (fun v : Fin N ↦ v.val) h)⟩
  have h : initialBits k s = Finset.univ.map f := by
    ext i
    simp only [initialBits,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_map]
    exact ⟨fun hi ↦ ⟨⟨i.val,hi⟩,rfl⟩,fun ⟨a,ha⟩ ↦ ha ▸ (show (f a).val < s from a.isLt)⟩
  simp [h]

theorem initial_mono (a b : ℕ) (h : a ≤ b) : initialBits k a ⊆ initialBits k b :=
  fun _ hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2.trans_le h⟩

noncomputable def orderedPlan : Plan k := fun l ↦
  match shape (native k) N pub l with
  | .quadratic i h => decide (h.val ≤ i.val)
  | _ => false

def laterEntry (s : ℕ) (a : Fin N) (l : Fin M) : Prop :=
  match shape (native k) N pub l with
  | .quadratic i h => s ≤ min i.val h.val ∧ a.val = max i.val h.val
  | _ => False

theorem ordered_entry (s : ℕ) (t u : Secret k)
    (he : readOnly k (initialBits k s) t = readOnly k (initialBits k s) u)
    (a : Fin N) (l : Fin M) (ha : ¬laterEntry k s a l) :
    delta k (orderedPlan k) t a l = delta k (orderedPlan k) u a l := by
  have hh (i : Fin N) (hi : i.val < s) : t i = u i :=
    congrFun he ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  unfold laterEntry at ha
  simp only [Affine.Digits.Feedback.delta,Matrix.of_apply,orderedPlan]
  cases h : shape (native k) N pub l with
  | zero => rfl
  | linear i => rfl
  | quadratic i b =>
    rw [h] at ha
    by_cases hb : b.val ≤ i.val
    · by_cases heq : a = i
      · have hl : b.val < s := by subst a; omega
        simp [Affine.Digits.Feedback.column,hb,hh b hl]
      simp [Affine.Digits.Feedback.column,hb,Pi.single_eq_of_ne heq]
    by_cases heq : a = b
    · have hl : i.val < s := by subst a; omega
      simp [Affine.Digits.Feedback.column,hb,hh i hl]
    simp [Affine.Digits.Feedback.column,hb,Pi.single_eq_of_ne heq]

theorem ordered_input (s : ℕ) (t u : Secret k)
    (he : readOnly k (initialBits k s) t = readOnly k (initialBits k s) u)
    (C : CType) (H : HType) (E : AType) (e : Body k) (a : Fin N) (l : Fin M)
    (ha : ¬laterEntry k s a l) :
    matrixInput k (orderedPlan k) j C t H E e a l =
      matrixInput k (orderedPlan k) j C u H E e a l := by
  simp only [matrixInput,Matrix.sub_apply,Matrix.add_apply,ordered_entry k s t u he a l ha]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
