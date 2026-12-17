import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftCycleEndpoint

/-! # Success after a difference of two independent paths -/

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

def Good (v : View k) (z : Piv) : Prop := Rows.accepts k (raw k v) (f (update k z v))

theorem good_sis (v : View k) (z : Piv) (H : HSeed k) :
    Good k f v z ↔ Solves k (matrix k H v) (candidate k v (f (update k z v))) :=
  (Projection.solves_iff k H v _).symm

noncomputable def credit (v : View k) (z : Piv) : ℝ :=
  if Good k f v z then 1 else 0

theorem credit_score (z : Piv) :
    expectation K (fun v ↦ credit k f v z) = jointSuccess k (shiftedGuess k f z) := by
  rw [exact_score]
  unfold Rows.score
  apply congrArg (expectation _)
  funext v
  exact if_congr Iff.rfl rfl rfl

theorem at_origin :
    expectation K (fun v ↦ credit k f v 0) = sisAt k f 0 := by
  rw [credit_score,sisAt,path,expectation_pure]

theorem shift_twice (z w : Piv) :
    shiftedGuess k (shiftedGuess k f z) w = shiftedGuess k f (w+z) := by
  funext v
  simp only [shiftedGuess,Correction.shifted,unpack,readView_storeTranscript,
    map_add,add_assoc,Prod.mk_add_mk,add_zero]

noncomputable def pairedCredit :=
  expectation μ fun u ↦ expectation μ fun v ↦ expectation K fun x ↦ credit k f x (v-u)

theorem paired_credit_eq :
    pairedCredit k f = expectation μ fun u ↦ sisAt k (shiftedGuess k f (-u)) (duration.eval k) := by
  simp only [pairedCredit,credit_score,sisAt,shift_twice,sub_eq_add_neg]

include hl hf in
theorem paired_decay :
    negligible (fun j ↦ ENNReal.ofReal (pairedCredit j (F j))) := by
  let A := fun j (u : Edges j) ↦ sisAt j (shiftedGuess j (F j) (-u)) (duration.eval j)
  choose a _ ha using fun j ↦ Finset.exists_max_image Finset.univ (A j) Finset.univ_nonempty
  let G := fun j ↦ shiftedGuess j (F j) (-(a j))
  have hg (j i) : Builds (wires j) {fun x ↦ G j x i} ((queryPoly B).eval j) := by
    rw [query_eval]
    exact (Correction.translate (native j) (publicSamples j)
      (show modulus j = 2^width j by unfold modulus; rfl) (fun x ↦ F j x i) (hf j i)
      (0,expand j (-(a j)))).budget (Nat.le_succ _)
  refine negligible_of_le ?_ (sis_decay hl _ G hg _ enough)
  intro j
  apply ENNReal.ofReal_le_ofReal
  rw [paired_credit_eq,← expectation_const (path (direction j) (duration.eval j)) (sisAt j (G j) _)]
  exact Span.mono_E _ fun u ↦ ha j u (Finset.mem_univ _)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
