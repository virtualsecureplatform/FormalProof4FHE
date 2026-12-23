import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationBodyGame

/-! # Revealing enough public bits to isolate the hidden completion -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.NativeSIS.BodyBit.Isolated
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine.Rigidity.Public.Rows.Projection
open LeftoverHash LatticeCrypto
open Correction.Affine (Secret Body)
open Correction.Affine.Rigidity.Public.Rows (Mask narrowBox)
open TFHE.NoiseBounds
open scoped Classical
open Disclosure.Selective.Counts
open Correction.Affine.Rigidity.Public (swap)
variable (k : ℕ)

local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "pub" => publicSamples k
local notation "E" => wideRadius k
local notation "row" => publicColumn (native k) (n := N) (p := pub)
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "V" => Fin N → R

local notation "key" => fixedRealView (p := pub) (native k) (fresh k)
local notation "J" => Option (Fin N) × Fin M
variable (s : Secret k)

open ErrorBits (parity parity_val)
local notation "vec" => Fin pub → R

def announced := scale k ^ 2 + 2*k + 2
def missing := N * scale k ^ 2 - 1
abbrev Label := Fin (announced k) → Bool
abbrev Hidden := Fin (missing k) → Bool
abbrev Partition := Flags k ≃ Label k × Hidden k

theorem lengths : announced k + missing k = pub := by
  have h : 0 < N * scale k ^ 2 := Nat.mul_pos
    (lt_of_lt_of_le (by decide) (GSWQuadraticPreimageParameters.dimension_ge k))
    (by unfold scale; positivity)
  unfold announced missing publicSamples GSWQuadraticPreimageParameters.growth
  rw [add_mul,one_mul]
  omega

def prefixBits : Partition k :=
  let e : Fin (announced k) ⊕ Fin (missing k) ≃ Fin pub :=
    finSumFinEquiv.trans (finCongr (lengths k))
  (Equiv.arrowCongr e.symm (Equiv.refl Bool)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)

theorem density : 2 * Fintype.card (Hidden k) = Fintype.card (Fin N → R) := by
  simp only [Hidden,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,ZMod.card,modulus,
    ← pow_mul]
  rw [mul_comm 2,← pow_succ]
  congr 1
  have h : 0 < N * scale k ^ 2 := Nat.mul_pos
    (lt_of_lt_of_le (by decide) (GSWQuadraticPreimageParameters.dimension_ge k))
    (by unfold scale; positivity)
  unfold missing
  rw [Nat.sub_add_cancel h,mul_comm]

variable (p : Partition k)

def unique (u : Flags k) (H : Seeds k) :=
  ∀ v : Flags k, (p v).1 = (p u).1 → binarySubsetSum H v = binarySubsetSum H u → v = u

theorem bad_count (u : Flags k) :
    (Finset.univ.filter fun H ↦ ¬unique k p u H).card * 2 ≤ Fintype.card (Seeds k) := by
  let alt := fun b : Hidden k ↦ p.symm ((p u).1,b)
  let bad := fun b : Hidden k ↦ Finset.univ.filter fun H : Seeds k ↦
    alt b ≠ u ∧ binarySubsetSum H (alt b) = binarySubsetSum H u
  have hc (b) : (bad b).card * Fintype.card (Fin N → R) ≤ Fintype.card (Seeds k) := by
    by_cases he : alt b = u
    · simp [bad,he]
    simpa only [bad,he,ne_eq,not_false_eq_true,true_and] using!
      (binarySubsetSum_isTwoUniversal (D := Fin pub) (G := V) _ _ he)
  have hs : (Finset.univ.filter fun H ↦ ¬unique k p u H) ⊆ Finset.univ.biUnion bad := by
    intro H hH
    have h := (Finset.mem_filter.mp hH).2
    unfold unique at h
    push Not at h
    obtain ⟨v,hv,hh,hn⟩ := h
    have he : alt (p v).2 = v := by simp [alt,← hv]
    exact Finset.mem_biUnion.mpr ⟨(p v).2,Finset.mem_univ _,by simp [bad,he,hh,hn]⟩
  apply le_of_mul_le_mul_right _ (Fintype.card_pos (α := Hidden k))
  rw [mul_assoc,density]
  refine (Nat.mul_le_mul_right _ ((Finset.card_le_card hs).trans Finset.card_biUnion_le)).trans ?_
  rw [Finset.sum_mul]
  refine (Finset.sum_le_sum (fun b _ ↦ hc b)).trans ?_
  simp [mul_comm]

theorem isolation (u : Flags k) :
    (1:ℝ)/2 ≤ expectation ($ᵗ Seeds k) fun H ↦ if unique k p u H then (1:ℝ) else 0 := by
  rw [SquaredBias.expectation_uniform_eq_sum_div,← Finset.sum_filter,Finset.sum_const,
    nsmul_eq_mul,mul_one,div_le_div_iff₀ (by norm_num) (by positivity),one_mul]
  have hh := Finset.card_filter_add_card_filter_not (s := Finset.univ) (unique k p u)
  rw [Finset.card_univ] at hh
  have hc := bad_count k p u
  exact_mod_cast (show Fintype.card (Seeds k) ≤
    (Finset.univ.filter (unique k p u)).card * 2 by omega)


theorem rebuild (X : Batch k) : write k (visible k X) (flags k X) = X := by
  rw [visible,overwrite,write_self]

theorem unique_key (X Y : Batch k) (H : Seeds k)
    (hu : unique k p (flags k X) H) (hv : visible k Y = visible k X)
    (hl : (p (flags k Y)).1 = (p (flags k X)).1)
    (he : syndrome k s Y H = syndrome k s X H) : Y = X := by
  have ht (Z : Batch k) : syndrome k s Z H =
      syndrome k s (visible k Z) H + binarySubsetSum H (flags k Z) := by
    simpa only [write_self] using syndrome_write k s Z (flags k Z) H
  rw [ht Y,ht X,hv,add_right_inj] at he
  calc
    Y = write k (visible k Y) (flags k Y) := (rebuild k Y).symm
    _ = X := by rw [hv,hu _ hl he,rebuild]


end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.NativeSIS.BodyBit.Isolated
