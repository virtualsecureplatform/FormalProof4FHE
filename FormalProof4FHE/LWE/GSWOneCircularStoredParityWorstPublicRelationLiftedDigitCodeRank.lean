import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeReplay

/-! # Binary span of differences between successful answers on one fiber -/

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



abbrev Bits := Fin N → ZMod 2

def asBits (s : Secret k) : Bits k := fun i ↦ if s i then 1 else 0

theorem bits_injective : Function.Injective (asBits k) := by
  intro s t h
  funext i
  have hi := congrFun h i
  cases hs : s i <;> cases ht : t i <;> simp [asBits,hs,ht] at hi ⊢

noncomputable def validAnswers (f : Guess k) (H : HType) (E : AType) (e : Body k) (p : Key) :
    Finset (Secret k) :=
  Finset.univ.filter fun a ↦ imageOf k p.1 a = p.2 ∧
    ∃ s ∈ fiber k p.1 p.2, query k f H E e p (residual k s) = a

def differences (S : Finset (Secret k)) : Submodule (ZMod 2) (Bits k) :=
  Submodule.span (ZMod 2)
    {v | ∃ a ∈ S, ∃ b ∈ S, v = asBits k a - asBits k b}

theorem answer_card (S : Finset (Secret k)) :
    S.card ≤ 2 ^ Module.finrank (ZMod 2) (differences k S) := by
  by_cases h : S.Nonempty
  · obtain ⟨b,hb⟩ := h
    let g : S → differences k S := fun a ↦ ⟨asBits k a - asBits k b,
      Submodule.subset_span ⟨a,a.property,b,hb,rfl⟩⟩
    have hg : Function.Injective g := by
      intro a a' ha
      exact Subtype.ext (bits_injective k (sub_left_inj.mp (congrArg Subtype.val ha)))
    let _ := Fintype.ofFinite (differences k S)
    have ht := Fintype.card_le_of_injective g hg
    rw [Fintype.card_coe, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card] at ht
    exact ht
  simp [Finset.not_nonempty_iff_eq_empty.mp h]

def rich (f : Guess k) (H : HType) (E : AType) (e : Body k) (p : Key) : Prop :=
  scale k ^ 5 - k < Module.finrank (ZMod 2) (differences k (validAnswers k f H E e p))

theorem thin_cover (f : Guess k) :
    ∃ g : Answers k, ∀ H E e p, ¬ rich k f H E e p →
      ∀ a ∈ validAnswers k f H E e p, listed k g H E e p a := by
  choose G hG using DigitResponse.enumerate k (capacity k)
  refine ⟨fun H E e p ↦ G (validAnswers k f H E e p),?_⟩
  intro H E e p h
  exact hG _ ((answer_card k _).trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) (le_of_not_gt h)))

theorem kernel_difference (f : Guess k) (H : HType) (E : AType) (e : Body k)
    (p : Key) {a b : Secret k} (ha : a ∈ validAnswers k f H E e p)
    (hb : b ∈ validAnswers k f H E e p) (hne : a ≠ b) :
    let v : Fin N → R := binaryEmbed a - binaryEmbed b
    v ≠ 0 ∧ (∀ i, v i = 0 ∨ v i = 1 ∨ v i = -1) ∧ v ᵥ* p.1 = 0 := by
  refine ⟨?_,?_,?_⟩
  · intro hz
    apply hne
    apply Disclosure.Selective.delta_injective k b
    unfold Disclosure.Selective.delta
    rw [hz,sub_self]
  · intro i
    cases ha' : a i <;> cases hb' : b i <;> simp [binaryEmbed,ha',hb']
  have h := ((Finset.mem_filter.mp ha).2.1).trans ((Finset.mem_filter.mp hb).2.1.symm)
  unfold imageOf at h
  rw [sub_vecMul,h,sub_self]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
