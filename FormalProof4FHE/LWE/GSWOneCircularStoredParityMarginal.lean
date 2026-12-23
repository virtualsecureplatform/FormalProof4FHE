import FormalProof4FHE.LWE.GSWOneCircularStoredParityIndependent

/-! # Factoring full-key pseudorandomness into independence and ordinary projected LWE -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Marginal
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval translated)
open Rigidity.Public (operational display)
open Splice (select join take give take_give give_size)
open scoped Classical

variable (k : ℕ) (D : ViewObserver k)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "AType" => Matrix (Fin N) (Fin M) R
local notation "K" => real (native k) N (publicSamples k) (fresh k)
local notation "U" => ideal (native k) N (publicSamples k)
local notation "Z" => zero (native k) N (publicSamples k) (fresh k)
local notation "read" => unpack (native k) (publicSamples k)
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)

open Independent (ordinary one_side)

variable (P : ProbComp (View k))

/-- The active inputs are filled independently of the LWE challenge. -/
noncomputable def cost :=
  LearningWithErrors.realAdvantage (binary N M (fresh k))
    (liftObserver (native k) N (publicSamples k) (ordinary k (give k D P)))

theorem law : cost k D P = (K >>= give k D P).boolDistAdvantage (U >>= give k D P) := by
  have he : evalDist (Z >>= ordinary k (give k D P)) = evalDist (K >>= give k D P) := by
    unfold ordinary give
    rw [evalDist_bind_bind_swap]
    conv_rhs => rw [evalDist_bind_bind_swap]
    exact evalDist_bind_congr' _ (one_side k D)
  unfold cost
  rw [← zero_advantage]
  unfold ProbComp.boolDistAdvantage
  rw [probOutput_congr rfl he,probOutput_congr rfl (Independent.uniform k _)]

def Secure : Prop :=
  ∀ (B : Polynomial ℕ) (O : ∀ j, ViewObserver j), Small O B →
    ∀ Q : ∀ j, ProbComp (View j), negligible (fun j ↦ ENNReal.ofReal (cost j (O j) (Q j)))

theorem of_pseudorandom (hp : Pseudorandom) : Secure := by
  intro B O ho Q
  simp_rw [law]
  exact hp B (fun j ↦ give j (O j) (Q j)) (fun j ↦ give_size j _ _ (ho j))

theorem of_lwe (hl : Hard dimension) : Secure := by
  intro B O ho Q
  let F := fun j ↦ ordinary j (give j (O j) (Q j))
  have hf : Small F (queryPoly B) := by
    intro j
    rw [query_eval]
    exact IntervalCover.Circuit.Gates.Decode.budget (translated (native j) (publicSamples j)
      (show modulus j = 2^width j by unfold modulus; rfl)
      (give_size j _ (Q j) (ho j)) (Independent.offset j)) (Nat.le_succ _)
  exact Restriction.wide_negligible (r := dimension)
    (fun j ↦ liftObserver (native j) (dimension j) (publicSamples j) (F j))
    (zero_native _ hl hf)

theorem equivalent (hm : Secure) {B : Polynomial ℕ} {O : ∀ j, ViewObserver j} (ho : Small O B) :
    negligible (fun j ↦ ENNReal.ofReal (Independent.gap j (O j))) ↔
      negligible (fun j ↦ ENNReal.ofReal (Splice.gap j (O j))) := by
  have hc := hm B O ho (fun j ↦ real (native j) (dimension j) (publicSamples j) (fresh j))
  exact Independent.of_expense O hc

theorem factor : Pseudorandom ↔ Secure ∧ Independent.Secure := by
  constructor
  · intro hp
    have hm := of_pseudorandom hp
    exact ⟨hm,fun B O ho ↦ (equivalent hm ho).mpr (Splice.of_pseudorandom hp B O ho)⟩
  · rintro ⟨hm,hi⟩
    exact Splice.pseudorandom_iff.mpr fun B O ho ↦ (equivalent hm ho).mp (hi B O ho)

theorem failure : ¬ Pseudorandom ↔ ¬ Secure ∨ ¬ Independent.Secure := by
  rw [factor,not_and_or]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Marginal
