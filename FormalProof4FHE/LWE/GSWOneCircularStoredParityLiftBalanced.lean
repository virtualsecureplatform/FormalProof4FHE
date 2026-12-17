import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftDegree

/-! # Simulating the stored signal while preserving every vertex sum -/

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


local notation "E" => allBits k
local notation "sig" => Triangle.signal (q := modulus k) 0
local notation "V" => Vertices k
local notation "Piv" => Edges k

def coefficients (m : Model k) : AType := Matrix.of fun i ↦ expand k (m.slopes i)

def translateBy (m : Model k) : Batch k :=
  (-((genuine k).1 + coefficients k m),expand k m.base)

theorem encode (m : Model k) (s : Secret k) :
    binaryEmbed s ᵥ* coefficients k m = expand k (linear k m.slopes s) := by
  funext j
  rw [linear,map_sum,Finset.sum_apply,vecMul,dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases h : s i <;> simp [binaryEmbed,coefficients,h]

theorem phase_model (m : Model k) (s : Secret k) :
    phase k (translateBy k m) s =
      binaryEmbed s ᵥ* (genuine k).1 + expand k (eval k m s) := by
  simp only [translateBy,phase,vecMul_neg,vecMul_add,encode,eval,map_add]
  abel

theorem phase_real (s : Secret k) :
    Q s = binaryEmbed s ᵥ* (genuine k).1 + expand k (sig s) := by
  have he := congrArg Prod.snd (split_signal k (s,0))
  simp only [actual,applyShift,genuine,Prod.snd_add,add_zero,cross_eq] at he
  exact he

abbrev Balanced (j : ℕ) := (degrees j).ker

def adjusted (z : Piv) : Signal k := Q + fun _ ↦ expand k z

def layer (j : Fin (N+1)) := [overlap k (fun _ ↦ true) j]

theorem layer_iff (j : Fin (N+1)) (s : Secret k) :
    Holds k (layer k j) s ↔ mass k s = (j.val : R) := by
  simp [Holds,layer,overlap,value,dotProduct,mass,binaryEmbed,sub_eq_zero]

theorem layer_unique (hk : 7 ≤ k) (s : Secret k) :
    ∃! j, Holds k (layer k j) s := by
  let j := Overlap.count s (fun _ ↦ true)
  have he : mass k s = (j.val : R) := by
    have h := Query.inner (q := modulus k) s (fun _ ↦ true)
    simpa [dotProduct,binaryEmbed,mass,j,Overlap.count] using h
  have hq : N < modulus k :=
    (Overlap.room k hk).trans_le (by
      simp only [modulus,cutoff]
      exact Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
  have hl (i : Fin (N+1)) : i.val < modulus k := by omega
  refine ⟨j,(layer_iff k j s).mpr he,fun i hi ↦ ?_⟩
  have ht := congrArg ZMod.val (he.symm.trans ((layer_iff k i s).mp hi))
  rw [ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt (hl j),Nat.mod_eq_of_lt (hl i)] at ht
  exact Fin.ext ht.symm

theorem large (hk : 7 ≤ k) : 3 ≤ N := by
  have ht := Nat.le_self_pow (show 5 ≠ (0:ℕ) by decide) (scale k)
  simp [dimension,RecursiveFeatureBootstrapParameters.dimension,
    RecursiveFeaturePublicKeyParameters.dimension,binaryDimension]
  unfold scale at *
  omega

theorem patch_layer (hk : 7 ≤ k) (j : Fin (N+1)) :
    ∃ w : Batch k, ∀ s, Holds k (layer k j) s →
      ∃ y : Balanced k, ∀ z : Balanced k,
      adjusted k (↑(z + y) : Piv) s = phase k (w + (0,expand k z.val)) s := by
  obtain ⟨m,hm⟩ := interpolate k (large k hk) j.val
  refine ⟨translateBy k m,fun s hs ↦ ?_⟩
  have hy : eval k m s - sig s ∈ (degrees k).ker := by
    rw [AddMonoidHom.mem_ker,map_sub,hm s ((layer_iff k j s).mp hs),sub_self]
  refine ⟨⟨_,hy⟩,fun z ↦ ?_⟩
  rw [phase_add,phase_model,adjusted,Pi.add_apply,phase_real]
  change _ + expand k (z.val + (eval k m s - sig s)) =
    _ + (expand k z.val - binaryEmbed s ᵥ* (0 : AType))
  rw [vecMul_zero,map_add,map_sub]
  abel

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice
