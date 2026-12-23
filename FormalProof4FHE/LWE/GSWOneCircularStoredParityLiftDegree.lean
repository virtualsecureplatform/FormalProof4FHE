import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftBlur

/-! # The vertex sums of all hidden pair pivots on a Hamming slice -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open scoped Classical

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "K" => real (native k) N (publicSamples k) (fresh k)
local notation "U" => ideal (native k) N (publicSamples k)
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)

open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
local notation "AType" => Mask k
local notation "Z" => zero (native k) N (publicSamples k) (fresh k)
local notation "noise" => ProbComp.sampleIID M (fresh k)

open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval)
local notation "Q" => StoredParity.signal (native k) (publicSamples k)
local notation "R" => ZMod (modulus k)
local notation "W" => (2 : ZMod (modulus k)) ^ cutoff k

abbrev Edges (j : ℕ) := Orbit.Pivots (modulus j) (dimension j)
abbrev Vertices (j : ℕ) := Fin (dimension j) → ZMod (modulus j)

local notation "E" => allBits k
local notation "sig" => Triangle.signal (q := modulus k) 0
local notation "V" => Vertices k
local notation "Piv" => Edges k

def degrees : Piv →+ V where
  toFun z i := ∑ j, Orbit.scalar E z i j
  map_zero' := by
    funext i
    apply Finset.sum_eq_zero
    intro j _
    have h := Orbit.scalar_add E (0 : Piv) 0 i j
    rw [add_zero] at h
    exact left_eq_add.mp h
  map_add' x y := by
    funext i
    simp only [Orbit.scalar_add,Finset.sum_add_distrib,Pi.add_apply]

def expand : Piv →+ Body k where
  toFun := Orbit.spread E (native k) (publicSamples k)
  map_add' := Orbit.spread_add E (native k) (publicSamples k)
  map_zero' := by
    have h := Orbit.spread_add E (native k) (publicSamples k) 0 0
    rw [add_zero] at h
    exact left_eq_add.mp h

def mass (s : Secret k) : R := ∑ i, binaryEmbed s i

theorem degrees_eq (s : Secret k) (i : Fin N) :
    degrees k (sig s) i = (1 - mass k s) * binaryEmbed s i := by
  change (∑ j : Fin N, Orbit.scalar E (sig s) i j) = _
  have hh : (Restriction.hidden E s : V) = binaryEmbed s := rfl
  have he (j : Fin N) : Orbit.scalar E (sig s) i j =
      (if j = i then binaryEmbed s i else (0:R)) - binaryEmbed s j * binaryEmbed s i := by
    rw [Orbit.scalar_signal,hh]
    by_cases h : j = i
    · subst j
      cases hi : s i <;> simp [binaryEmbed,hi]
    simp [h,mul_comm]
  simp only [he,Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true,
    ← Finset.sum_mul,mass,sub_mul,one_mul]

def pairBits (i j : Fin N) : Secret k := fun t ↦ decide (t = i ∨ t = j)

theorem pair_degree (i j : Fin N) (h : i ≠ j) (t : Fin N) :
    degrees k (sig (pairBits k i j)) t =
      -((if t = i then 1 else 0) + if t = j then 1 else 0) := by
  have he (u : Fin N) : (binaryEmbed (pairBits k i j) u : R) =
      (if u = i then 1 else 0) + if u = j then 1 else 0 := by
    by_cases hi : u = i
    · subst u; simp [binaryEmbed,pairBits,h]
    simp [binaryEmbed,pairBits,hi]
  rw [degrees_eq,mass]
  simp only [he,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  ring

theorem transfer_edge (hn : 3 ≤ N) (p i : Fin N) :
    ∃ z : Piv, ∀ t, degrees k z t =
      (if t = i then 1 else 0) - if t = p then 1 else 0 := by
  have hh : ∃ j : Fin N, j ≠ i ∧ j ≠ p := by
    have hc : ({i,p} : Finset (Fin N)).card < (Finset.univ : Finset (Fin N)).card := by
      rw [Finset.card_univ,Fintype.card_fin]
      exact lt_of_le_of_lt (Finset.card_insert_le _ _) (by rw [Finset.card_singleton]; omega)
    obtain ⟨j,_,hj⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
    exact ⟨j,by simpa using hj⟩
  obtain ⟨j,hj,hp⟩ := hh
  refine ⟨sig (pairBits k p j) - sig (pairBits k i j),fun t ↦ ?_⟩
  rw [map_sub,Pi.sub_apply,pair_degree k p j hp.symm,pair_degree k i j hj.symm]
  ring

def linear (A : Fin N → Piv) (s : Secret k) : Piv :=
  ∑ i, if s i then A i else 0

theorem slopes (hn : 3 ≤ N) (h : R) (p : Fin N) :
    ∃ A : Fin N → Piv, ∀ s t, degrees k (linear k A s) t =
      (1-h) * (binaryEmbed s t - mass k s * (if t = p then 1 else 0)) := by
  choose a ha using transfer_edge k hn p
  refine ⟨fun i ↦ (1-h).val • a i,fun s t ↦ ?_⟩
  have he (i : Fin N) :
      degrees k (if s i then (1-h).val • a i else 0) t =
        (1-h) * (binaryEmbed s i * (if t = i then 1 else 0) -
          binaryEmbed s i * (if t = p then 1 else 0)) := by
    cases hi : s i
    · simp [binaryEmbed,hi]
    rw [ite_eq_left rfl,map_nsmul,Pi.smul_apply,nsmul_eq_mul,ZMod.natCast_zmod_val,ha]
    simp [binaryEmbed,hi]
  rw [linear,map_sum,Finset.sum_apply]
  simp only [he,← Finset.mul_sum,Finset.sum_sub_distrib,mass,
    mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  by_cases ht : t = p <;> simp [ht]

structure Model (j : ℕ) where
  base : Edges j
  slopes : Fin (dimension j) → Edges j

def eval (m : Model k) (s : Secret k) : Piv := m.base + linear k m.slopes s

theorem interpolate (hn : 3 ≤ N) (h : R) :
    ∃ m : Model k, ∀ s, mass k s = h → degrees k (eval k m s) = degrees k (sig s) := by
  by_cases he : ∃ r, mass k r = h
  · obtain ⟨r,hr⟩ := he
    obtain ⟨A,ha⟩ := slopes k hn h ⟨0,by omega⟩
    refine ⟨⟨sig r - linear k A r,A⟩,fun s hs ↦ ?_⟩
    funext t
    simp only [eval,map_add,map_sub,Pi.add_apply,Pi.sub_apply,ha,degrees_eq,hs,hr]
    ring
  exact ⟨⟨0,0⟩,fun s hs ↦ (he ⟨s,hs⟩).elim⟩

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice
