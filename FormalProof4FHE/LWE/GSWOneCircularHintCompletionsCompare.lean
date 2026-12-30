import FormalProof4FHE.LWE.GSWOneCircularHintListsSecurity
import FormalProof4FHE.LWE.GSWOneCircularHiddenHintSecurity

/-! # The remaining completions of a compressed hint record -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.HintCompletions
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction hiding fixed
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FreeSet (aux)
open IntervalTriangle (Table)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open ColumnSum (reader)

open SignedError (symmetric)
open PairSyndrome (hint)

open FirstStable (no)

open SingleHint (decode Fits)

open HintAgreement (conditional)
open HintLists (win)
open HiddenHint (erase fill check)

/-! ## Reconstructing a visible hint with a short additional code -/

section

/-! ## A record of the visible bits and a short code for the remaining ambiguity -/

section

variable (k : ℕ)
local notation "R" => ZMod (modulus (FreeSet.index k))
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "Rows" => Bits (Nat.choose (aux k) 2)
local notation "Lists" l:arg => Fin l → Bits (Nat.choose (aux k) 2)
variable {l : ℕ}

def Separates (c : Col) (R' : Rows → Rows) (L : Rows → Fin l) :=
  ∀ h y, R' (erase k c h) = R' (erase k c y) →
    L (erase k c h) = L (erase k c y) → erase k c h = erase k c y

noncomputable def representative (R' : Rows → Rows) (L : Rows → Fin l) (z : Rows)
    (i : Fin l) : Rows :=
  if h : ∃ y, R' y = z ∧ L y = i then h.choose else fun _ ↦ false

noncomputable def candidates (c : Col) (R' : Rows → Rows) (L : Rows → Fin l)
    (z : Rows) : Lists l := fun i ↦
  fill k c (representative k (fun y ↦ R' (erase k c y)) (fun y ↦ L (erase k c y)) (R' z) i)

theorem erasing (c : Col) (z : Rows) : erase k c (erase k c z) = erase k c z := by
  simp [HiddenHint.erase]

theorem available (c : Col) {R' : Rows → Rows} {L : Rows → Fin l}
    (hr : Separates k c R' L) (h : Rows) :
    h ∈ Set.range (candidates k c R' L (erase k c h)) ↔ h c = true := by
  constructor
  · rintro ⟨i,hi⟩
    rw [← hi]
    simp [candidates,HiddenHint.fill]
  intro hc
  let i := L (erase k c h)
  let z := R' (erase k c h)
  let y := representative k (fun t ↦ R' (erase k c t)) (fun t ↦ L (erase k c t)) z i
  have hp : R' (erase k c y) = z ∧ L (erase k c y) = i := by
    have hx : ∃ t, R' (erase k c t) = z ∧ L (erase k c t) = i := ⟨h,rfl,rfl⟩
    unfold y representative
    rw [dite_eq_left hx]
    exact hx.choose_spec
  have ht := hr y h hp.1 hp.2
  refine ⟨i,?_⟩
  change fill k c y = h
  have hh : fill k c y = fill k c (erase k c y) := by simp [HiddenHint.fill,HiddenHint.erase]
  rw [hh,ht,(HiddenHint.completed k c h).2,ite_eq_left hc]

theorem constant (c : Col) (R' : Rows → Rows) (L : Rows → Fin l)
    {h y : Rows} (he : R' h = R' y) :
    candidates k c R' L h = candidates k c R' L y := by
  unfold candidates
  rw [he]

end

end

/-! ## A list defined by the visible record and an exact success identity -/

section

/-! ## True hint prediction as membership in a set of one completions -/

section

variable (k : ℕ)
local notation "n" => Nat.choose (aux k) 2
local notation "R" => ZMod (modulus (FreeSet.index k))
local notation "T" => IntervalTriangle.signals k
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "Rows" => Bits (Nat.choose (aux k) 2)
local notation "quad" => PackedTriangle.source (symmetric (narrow (FreeSet.index k)))
  (IntervalOrdinary.correction k)
local notation "Joint" => Bits (Nat.choose (aux k) 2) → Table k → ProbComp Bool
local notation "Lists" l:arg => Fin l → Bits (Nat.choose (aux k) 2)
local notation "Query" l:arg => Bits (Nat.choose (aux k) 2) × (Fin l → Bits (Nat.choose (aux k) 2))
variable {l : ℕ}

def Reads (c : Col) (R' : Rows → Rows) (D : Joint) :=
  ∀ h y, R' (erase k c h) = R' (erase k c y) →
    D (erase k c h) = D (erase k c y)

noncomputable def query (j : ℕ) (R' : Rows → Rows) (L : Rows → Fin l) : ProbComp (Query l) :=
  if hj : j < n then
    (fun h ↦ (h,candidates k ⟨j,hj⟩ R' L (erase k ⟨j,hj⟩ h))) <$> ($ᵗ Rows)
  else pure (fun _ ↦ false,fun _ _ ↦ false)

noncomputable def reader (j : ℕ) (R' : Rows → Rows) (L : Rows → Fin l)
    (D : (Lists l) → Table k → ProbComp Bool) : Joint :=
  if hj : j < n then fun z ↦ D (candidates k ⟨j,hj⟩ R' L z) else fun _ _ ↦ pure false

theorem seen {j : ℕ} (hj : j < n) (R' : Rows → Rows) (L : Rows → Fin l)
    (D : (Lists l) → Table k → ProbComp Bool) :
    Reads k ⟨j,hj⟩ R' (reader k j R' L D) := by
  intro h y he
  rw [reader,dite_eq_left hj,constant k _ _ L he]

theorem build (j : ℕ) (R' : Rows → Rows) (L : Rows → Fin l)
    (D : (Lists l) → Table k → ProbComp Bool) {p : ℕ} (hd : ∀ A, Mixture T (D A) p) :
    Fits k (reader k j R' L D) p := by
  unfold reader
  split
  · exact fun h ↦ hd _
  exact fun _ ↦ VoteCurve.constant _ _ _

theorem at_hint (c : Col) {R' : Rows → Rows} {L : Rows → Fin l}
    (hr : Separates k c R' L) (D : (Lists l) → Table k → ProbComp Bool) (h : Rows) :
    score quad (SingleHint.aligned k (check k c (D ∘ candidates k c R' L)) h) =
      win k h (candidates k c R' L (erase k c h)) (D (candidates k c R' L (erase k c h))) := by
  simp only [HintLists.win,available k c hr,SingleHint.aligned,HiddenHint.check,Function.comp_apply]
  cases h c
  · change score quad (no (D (candidates k c R' L (erase k c h)) ∘ (decode k h).symm)) =
      1 - conditional k h (D (candidates k c R' L (erase k c h)))
    exact HintAgreement.complement _ _
  rfl

theorem identity {j : ℕ} (hj : j < n) {R' : Rows → Rows} {L : Rows → Fin l}
    (hr : Separates k ⟨j,hj⟩ R' L) (D : (Lists l) → Table k → ProbComp Bool) :
    HiddenHint.probability k j (reader k j R' L D) =
      HintLists.success k (query k j R' L) D := by
  rw [HiddenHint.probability,dite_eq_left hj,reader,dite_eq_left hj,
    HiddenHint.success,SingleHint.true_law,HintLists.success,query,dite_eq_left hj,
    map_eq_bind_pure_comp,Span.bind_E,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card]
  refine Finset.expect_congr rfl fun h _ ↦ ?_
  rw [Function.comp_apply,expectation_pure]
  exact at_hint k _ hr D h

end

end

end FormalProof4FHE.LWE.GSWOneCircular.HintCompletions
