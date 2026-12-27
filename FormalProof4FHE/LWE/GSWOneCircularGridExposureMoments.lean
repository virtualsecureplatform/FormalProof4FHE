import FormalProof4FHE.LWE.GSWOneCircularUpperClassSecurity

/-! # Upper pair changes on a translated parity grid -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.GridExposure

open GSWSelfKey Prediction GSWSampling Security GSWStoredSecurityView
open GSWQuadraticPreimageParameters RecursiveQuadraticParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)
open Extrapolate (score)
open Tangent.Clique.Direct.Flip.Original (size size_eq)

open NativeHints (observeBody translated)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
open FreshLabels (Kernel)
open AffineRelations (group terms IsRelation)
open ClassRank (Directions includeShift Supports Fits Energy gap Secure)
open FreshEntropy (reserve Source)
open NativeHints (address relevant body upperPart penalty erase_lower)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow)
open RelationNoise (coefficient)
open Finsupp (linearCombination)
open UpperClass (fiber phase)
open ParityGrid (Layout through)
open GridMoments (table supportAt layer)
open NativeHints (expose)
open NativeCarry (shift)

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Pub" => publicSamples k
local notation "Y" => StoredParity.Circuit.Correction.Affine.Body k
local notation "Q" => ZMod (modulus k)
local notation "Pos" => Fin (dimension k)
local notation "Dig" => Fin (TFHE.Gadget.Base.Parameters.levels (native k))
local notation "allBits" => (Finset.univ : Finset (Fin (dimension k)))
variable {t a : ℕ} (ι : Layout (dimension k) t (a+2)) (l : Bits (dimension k))
local notation "Word" => Finset (Fin t)
local notation "Pair" => Pos → Pos → Q
local notation "hClass" => group k (fiber k ι l) (phase k)

theorem form {v : Y} (hv : v ∈ hClass) :
    ∃ M : Word → ℤ, (∀ i j, (table ι l M i j : Q) = (table ι l M j i : Q)) ∧
      (∀ j : Fin Pub, v (publicColumn (native k) (n := N) (p := Pub) j) = 0) ∧
      (∀ i d, v (levelRow k (i,0) d) = 0) ∧
      ∀ (i j : Pos) (b : Dig), v (levelRow k (i,j.succ) b) =
        if relevant k allBits (i,j,b) then -((2:Q)^b.val) * (table ι l M i j : Q) else 0 := by
  obtain ⟨z,hz,hp,hd,h⟩ := UpperClass.shape k hv
  obtain ⟨M,he⟩ := GridMoments.all_pairs k ι l (by omega) (fun _ hx ↦ hx) z hz
  refine ⟨M,fun i j ↦ ?_,hp,hd,fun i j b ↦ ?_⟩
  · rw [← he,← he,RelationNoise.symmetric k z i j]
  rw [h,he]

theorem digit (M : Word → ℤ) (i j : Pos) :
    ∃ e : Q, (table ι l M i j : Q) =
      2 * (2^a * ((layer (a+2) M (supportAt ι i j) : Q) + 2*e)) := by
  obtain ⟨x,hx⟩ := GridMoments.leading ι l (by omega) M i j
  refine ⟨(x:Q),?_⟩
  rw [sub_eq_iff_eq_add.mp hx,show a+2-1 = a+1 by omega]
  push_cast
  ring

theorem multiple (M : Word → ℤ) (hs : ∀ i j, (table ι l M i j : Q) = (table ι l M j i : Q)) :
    ∃ E : Pair, NativeCarry.Symmetric k E ∧
      ∀ i j, (table ι l M i j : Q) = 2 * (2^a * E i j) := by
  have he (i j : Pos) : ∃ e : Q, (table ι l M i j : Q) = 2 * (2^a * e) := by
    obtain ⟨e,he⟩ := digit k ι l M i j
    exact ⟨_,he⟩
  choose E hE using he
  refine ⟨fun i j ↦ E (min i j) (max i j),fun i j ↦ ?_,fun i j ↦ ?_⟩
  · dsimp
    rw [min_comm,max_comm]
  dsimp
  rw [← hE]
  rcases le_total i j with h | h
  · rw [min_eq_left h,max_eq_right h]
  rw [min_eq_right h,max_eq_left h,hs i j]

theorem small {v : Y} (hv : v ∈ hClass) (i j : Pos) (b : Dig)
    (hs : (supportAt ι i j).card ≤ a+2) : v (levelRow k (i,j.succ) b) = 0 := by
  obtain ⟨M,_,_,_,h⟩ := form k ι l hv
  rw [h,GridMoments.affine_pair ι l M hs,Int.cast_zero,mul_zero,ite_self]

theorem express {v : Y} (hv : v ∈ hClass) :
    ∃ E : Pair, NativeCarry.Symmetric k E ∧ v = shift k allBits (fun i j ↦ 2^a * E i j) := by
  obtain ⟨M,hs,hp,hd,h⟩ := form k ι l hv
  obtain ⟨E,hE,he⟩ := multiple k ι l M hs
  refine ⟨E,hE,?_⟩
  funext c
  refine NativeCarry.each k (P := fun t ↦ v t = shift k allBits (fun i j ↦ 2^a * E i j) t)
    ?_ ?_ c
  · intro i
    rw [hp,NativeCarry.public_zero]
  rintro ⟨i,j⟩ b
  cases j using Fin.cases with
  | zero => rw [hd,NativeCarry.linear]
  | succ j => rw [h,NativeCarry.pair,he]

theorem unchanged {v : Y} (hv : v ∈ hClass) (b : Y) :
    expose k allBits (b+v) = expose k allBits b ∧ through k a (b+v) = through k a b := by
  obtain ⟨E,hE,rfl⟩ := express k ι l hv
  constructor
  · have he : NativeCarry.Symmetric k (fun i j ↦ 2^a * E i j) := by
      intro i j
      dsimp
      rw [hE i j]
    rw [NativeHints.expose_add,NativeCarry.cancel k _ _ he,add_zero]
  funext i j ℓ
  unfold through
  erw [Pi.add_apply,NativeCarry.pair]
  split
  · exact ParityGrid.low k ℓ _ _
  rw [add_zero]

end

end FormalProof4FHE.LWE.GSWOneCircular.GridExposure
