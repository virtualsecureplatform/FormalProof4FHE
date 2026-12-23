import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftCycleWitness

/-! # Sufficient conditions on one genuine input, allowing arbitrary path labels -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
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

local notation "I" => Fin (dimension k)
local notation "entry" => Orbit.scalar (allBits k)

local notation "J" => Triangle.Index (dimension k)


attribute [local instance] dim_ne
local notation "T" => direction k
local notation "nSq" => (dimension k * dimension k : ℕ)

variable (f : Guess k)
local notation "src" => Correction.source k

local notation "μ" => path (direction k) (duration.eval k)
local notation "Δ" => Edges k
variable (hl : Hard dimension) (B : Polynomial ℕ) (F : ∀ j, Guess j)
    (hf : ∀ j i, Builds (wires j) {fun v ↦ F j v i} (B.eval j))

variable (m : ℕ)
local notation "A" => Fin m → Edges k
local notation "ν" => ProbComp.sampleIID m μ

variable {𝕜 : Type} [Field 𝕜] (L : Matrix (Edges k) (Edges k) 𝕜)

variable (x : View k) (b : ℕ)

theorem exact_witness (hr : L.rank ≤ b) (hd : ∀ u, L u u ≠ 0)
    (hc : ∀ u v, L u v ≠ 0 → Good k f x (v-u)) :
    Witness k f x b := by
  refine ⟨𝕜,inferInstance,L,hr,?_,?_⟩
  · simp [diagMass,nz,hd,expectation_const]
  have he : jointMass k L = correctMass k f L x := by
    apply congrArg (expectation _)
    funext u
    apply congrArg (expectation _)
    funext v
    by_cases h : L u v = 0
    · simp [nz,h]
    simp [credit,hc u v h]
  rw [← he]
  exact le_mul_of_one_le_left (joint_nonneg _ _) (by simp)

theorem factors {r : ℕ} (hr : r ≤ b) (left right : Edges k → Fin r → 𝕜)
    (hd : ∀ u, left u ⬝ᵥ right u ≠ 0)
    (hc : ∀ u v, left u ⬝ᵥ right v ≠ 0 → Good k f x (v-u)) :
    Witness k f x b := by
  let M' : Matrix (Edges k) (Fin r) 𝕜 := Matrix.of left
  let Q' : Matrix (Edges k) (Fin r) 𝕜 := Matrix.of right
  apply exact_witness k f (M' * Q'ᵀ) x b _ hd hc
  exact (Matrix.rank_mul_le_left _ _).trans (M'.rank_le_card_width.trans (by simpa))

theorem labels (tag : Edges k → Fin b)
    (hc : ∀ u v, tag u = tag v → Good k f x (v-u)) :
    Witness k f x b := by
  let w := fun u i ↦ if tag u = i then (1:ℚ) else 0
  have he (u v) : w u ⬝ᵥ w v = if tag v = tag u then 1 else 0 := by
    simp [w,dotProduct,eq_comm]
  apply factors k f x b le_rfl w w
  · intro u; simp [he]
  intro u v h
  by_cases hv : tag v = tag u
  · exact hc u v hv.symm
  simp [he,hv] at h

theorem label_return (tag : Edges k → Fin b) (hg : Good k f x 0)
    (hc : ∀ u v, tag u = tag v → f (update k (v-u) x) = f (update k 0 x)) :
    Witness k f x b := by
  apply labels k f x b tag
  intro u v h
  rw [Good,hc u v h]
  exact hg

theorem genuine_score : sisAt k f 0 = Rows.score k f := by
  rw [← at_origin,Rows.score,expectation_congr_evalDist (Public.operational k),
    expectation_congr_evalDist (Public.operational k),expectation_map,expectation_map]
  apply congrArg (expectation _)
  funext y
  simp only [credit,Good,update,Public.display,raw,readView_storeTranscript,map_zero,
    Prod.mk_zero_zero,add_zero]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
