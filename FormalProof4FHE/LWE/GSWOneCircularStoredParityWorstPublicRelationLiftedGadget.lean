import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationSystem

/-! # Exact gadget block for a single short relation on all GSW rows -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine.Rigidity.Public.Rows.Projection
open LeftoverHash LatticeCrypto
open Correction.Affine (Secret Body)
open Correction.Affine.Rigidity.Public.Rows (Mask narrowBox)
open TFHE.NoiseBounds
open scoped Classical
variable (k : ℕ)

local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "pub" => publicSamples k
local notation "E" => wideRadius k
local notation "row" => publicColumn (native k) (n := N) (p := pub)
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "V" => Fin N → R

open Sum (inl inr)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic (Has BatchSize)
open IntervalCover.Circuit.Gates.Validation (residue residueCost)
open GSWQuadraticPreimageGSW
local notation "W" => TFHE.Gadget.Base.Parameters.levels (native k)
local notation "Q" => StoredParity.signal (native k) pub
local notation "col" => Fin.natAdd (publicSamples k)

abbrev Index := Fin N × Fin (N+1)
abbrev Products := Index k → R

def factor (i : Index k) (s : Secret k) := s i.1 && Fin.cases true s i.2
def product (s : Secret k) : Products k := fun i ↦ if factor k i s then 1 else 0

def levelRow (i : Index k) (d : Fin W) :=
  col (selfKeyColumn i.1 i.2 d)

def gadgetBlock : Matrix (Fin M) (Index k) R := fun j ↦
  Fin.addCases (fun _ ↦ 0) (fun c ↦
    let a := selfKeyPosition N W c
    Pi.single (a.1,a.2.1) (if a.2.1 = 0 then (2:R)^a.2.2.val else -((2:R)^a.2.2.val))) j

theorem at_public (z : Products k) (j : Fin pub) :
    (gadgetBlock k *ᵥ z) (row j) = 0 := by
  simp [mulVec,gadgetBlock,publicColumn,count,errorCount]

theorem at_level (z : Products k) (i : Index k) (d : Fin W) :
    (gadgetBlock k *ᵥ z) (levelRow k i d) =
      (if i.2 = 0 then (2:R)^d.val else -((2:R)^d.val)) * z i := by
  change gadgetBlock k (levelRow k i d) ⬝ᵥ z = _
  simp only [gadgetBlock,levelRow,count,errorCount,Fin.addCases_right,selfKeyPosition_selfKeyColumn,
    single_dotProduct]

theorem signal_product (s : Secret k) : gadgetBlock k *ᵥ product k s = Q s := by
  funext j
  unfold count errorCount at j
  refine Fin.addCases (fun a ↦ ?_) (fun c ↦ ?_) j
  · exact (at_public k _ a).trans (GSWMixedRandomization.jointSignal_public
      (TFHE.Gadget.Base.gadget (native k)) (binaryEmbed s) a).symm
  have hh (u : Fin N) (v : Fin (N+1)) (d : Fin W) :
      (gadgetBlock k *ᵥ product k s) (levelRow k (u,v) d) = Q s (levelRow k (u,v) d) := by
    rw [at_level]
    unfold signal levelRow errorCount GSWMixedStoredView.shape GSWMixedStoredView.weight
    rw [GSWMixedRandomization.jointSignal_control]
    cases v using Fin.cases with
    | zero =>
      rw [selfKey_body_phase]
      simp [product,factor,binaryEmbed,TFHE.Gadget.Base.gadget,native,mul_comm]
    | succ v =>
      rw [selfKey_mask_phase]
      cases hu : s u <;> cases hv : s v <;>
        simp [product,factor,binaryEmbed,TFHE.Gadget.Base.gadget,native,hu,hv]
  let a := selfKeyPosition N W c
  have he : selfKeyColumn a.1 a.2.1 a.2.2 = c := by
    simp only [a,selfKeyColumn,selfKeyPosition,Prod.mk.eta,Equiv.apply_symm_apply]
  simpa only [levelRow,he] using hh a.1 a.2.1 a.2.2

theorem no_difference (hk : 3 ≤ k) (z : Products k)
    (h : ∀ j, (centeredRepr ((gadgetBlock k *ᵥ z) j)).natAbs ≤ 2*E) : z = 0 := by
  have hp : 0 < E := by unfold wideRadius GSWOneCircular.weight radius; positivity
  have hq : 8 * E < modulus k := by
    rw [← radius_eq k (by omega)]
    exact Nat.mul_lt_mul_of_pos_right (lt_of_lt_of_le (by decide : 8 < 2^4)
      (Nat.pow_le_pow_right (by decide) (by unfold scale; omega))) hp
  funext i
  have step (d : ℕ) (hd : d < W) (hz : (2:R)^(d+1) * z i = 0) :
      (2:R)^d * z i = 0 := by
    let x := (2:R)^d * z i
    have hb : (centeredRepr x).natAbs ≤ 2*E := by
      have ht := h (levelRow k i ⟨d,hd⟩)
      rw [at_level] at ht
      split at ht
      · exact ht
      simpa only [neg_mul,centeredRepr_natAbs_neg] using ht
    have he : ((centeredRepr x + centeredRepr x : ℤ) : R) = 0 := by
      rw [Int.cast_add,← centeredRepr_intCast,← two_mul]
      simpa [x,pow_succ',mul_assoc] using hz
    have ha := centeredRepr_intCast_eq_of_natAbs_le (q := modulus k)
      (centeredRepr x + centeredRepr x) (b := 4*E) (by omega) (by omega)
    rw [he] at ha
    have hz0 := centeredRepr_natCast_natAbs_le (q := modulus k) 0
    rw [Nat.cast_zero] at hz0
    change x = 0
    rw [centeredRepr_intCast x,show centeredRepr x = 0 by omega,Int.cast_zero]
  have last : (2:R)^W * z i = 0 := by
    have hc : (2:R)^W = 0 := by
      rw [show (2:R) = ((2:ℕ):R) by norm_num,← Nat.cast_pow]
      rw [show 2 ^ W = modulus k by unfold modulus; rfl]
      exact ZMod.natCast_self (modulus k)
    rw [hc,zero_mul]
  have hd : ∀ d ≤ W, (2:R)^d * z i = 0 := by
    intro d hle
    induction hle using Nat.decreasingInduction with
    | self => exact last
    | of_succ d hd ih => exact step d hd ih
  simpa using hd 0 (Nat.zero_le _)

theorem no_short (hk : 3 ≤ k) (z : Products k)
    (h : ∀ j, (centeredRepr ((gadgetBlock k *ᵥ z) j)).natAbs ≤ E) : z = 0 :=
  no_difference k hk z (fun j ↦ (h j).trans (by omega))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
