import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftCycleResidual

/-! # What a remaining success must imply over every field -/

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

noncomputable def successMatrix (Y : Type) [Field Y] : Matrix Δ Δ Y :=
  Matrix.of fun u v ↦ if Good k f x (v-u) then 1 else 0

theorem high_rank (hg : Good k f x 0) (hn : ¬Witness k f x b) (Y : Type) [Field Y] :
    b < (successMatrix k f x Y).rank := by
  by_contra! hr
  apply hn
  apply exact_witness k f (successMatrix k f x Y) x b hr
  · intro u; simp [successMatrix,hg]
  intro u v h
  by_contra h'
  simp [successMatrix,h'] at h

theorem identity_minor (z : A) (hi : Isolated k f m x z) (Y : Type) [Field Y] :
    (successMatrix k f x Y).submatrix z z = 1 := by
  ext i j
  simp only [successMatrix,Matrix.submatrix_apply,Matrix.of_apply,hi i j,Matrix.one_apply]

/-- A label can depend on the entire view. Only its range is bounded. -/
def Labelled (P : Polynomial ℕ) : Prop :=
  ∀ j v, Good j (F j) v 0 →
    ∃ tag : Edges j → Fin (P.eval j), ∀ u w, tag u = tag w →
      F j (update j (w-u) v) = F j (update j 0 v)

include hl hf in
theorem labelled_secure (P : Polynomial ℕ) (hp : Labelled F P) :
    negligible (fun j ↦ ENNReal.ofReal (Rows.kernelScore j (F j))) := by
  refine negligible_of_le ?_ (covered_secure hl B F hf P)
  intro j
  rw [← Rows.kernel_score,← genuine_score,← at_origin]
  apply ENNReal.ofReal_le_ofReal
  apply Span.mono_E
  intro v
  by_cases hg : Good j (F j) v 0
  · obtain ⟨tag,ht⟩ := hp j v hg
    have hw := label_return j (F j) v (P.eval j) tag hg ht
    simp [credit,hg,hw]
  simp [credit,hg]

theorem obstruction (failure : ¬Circular) :
    ¬Hard dimension ∨
      ∃ (P : Polynomial ℕ) (G : ∀ j, Guess j),
        (∀ j i, Builds (wires j) {fun v ↦ G j v i} (P.eval j)) ∧
        (∀ R' : Polynomial ℕ, ¬Labelled G R') ∧
        ∀ R' Q' : Polynomial ℕ, ¬negligible (fun j ↦ ENNReal.ofReal
          (residualMass j (G j) (Q'.eval j + 1) (R'.eval j))) := by
  by_cases hard : Hard dimension
  · right
    have hn := mt (Rows.circular_iff_prefix hard).mpr failure
    push Not at hn
    obtain ⟨P,G,hg,hbad⟩ := hn
    refine ⟨P,G,hg,?_,fun R' Q' he ↦ hbad ((residual_iff hard P G hg R' Q').mpr he)⟩
    intro R' hR
    have hs := labelled_secure hard P G hg R' hR
    simp_rw [← Rows.kernel_score] at hs
    exact hbad hs
  exact Or.inl hard

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
