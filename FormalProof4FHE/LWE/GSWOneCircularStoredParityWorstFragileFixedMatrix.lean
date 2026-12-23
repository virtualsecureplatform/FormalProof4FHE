import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstFragileFixedTransfer

/-! # Predicting any signed solution with exterior advice -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Fragile
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent Tangent.Clique.Direct.Reorder.Block.Fixed
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Restriction
open Correction.Affine (Secret Body)
open Correction.Affine.Rigidity.Public (verify verified)
open Correction.Affine.Rigidity.Public.Rows.Projection (depth)

variable (k : ℕ) (f : Guess k)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "g" => native k
local notation "PP" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "fixedKey" => fixedRealView (p := publicSamples k) (native k) (fresh k)
variable {r : ℕ → ℕ} (e : LayoutAt r k)


local notation "phaseAt" => Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.phase g PP
open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled point_mix signed_prod SignedCost)

open Correction.Affine.Digits
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
local notation "j₀" => Swap.first k

local notation "Idx" => Fin (prime k ^ 2)

local notation "read" => unpack g PP
variable (p : Strategy k)

def exposed (v : View k) : Prop :=
  ∃ y, SignedSIS.Solves k v y ∧ predicts k p (leg k y) (read v)

noncomputable def candidate (v : View k) : Secret k :=
  if h : exposed k p v then leg k (Classical.choose h) else Swap.fallback k

theorem candidate_support : SupportsGuess k (candidate k p) p := by
  intro X
  unfold candidate
  split
  next h =>
    right
    simpa only [unpack,readView_storeTranscript] using (Classical.choose_spec h).2
  exact Or.inl rfl

theorem candidate_valid (hk : 1 ≤ k) (v : View k) (h : exposed k p v) :
    BinaryMatrix.Solution k v (candidate k p v) := by
  rw [candidate,dite_eq_left h]
  exact ⟨_,rfl,SignedSIS.extract k hk v _ (Classical.choose_spec h).1⟩

theorem exposed_secure (hl : Hard depth) (B : Polynomial ℕ) (P : ∀ j, Strategy j)
    (hp : ∀ j, Budgeted j (P j) (B.eval j)) :
    negligible (fun j ↦ ENNReal.ofReal (plantedMass j (exposed j (P j)))) := by
  refine negligible_of_eventuallyLE ?_ (supported_projected hl B _ P hp
    (fun j ↦ candidate_support j _))
  filter_upwards [Filter.eventually_ge_atTop 1] with j hj
  apply ENNReal.ofReal_le_ofReal
  refine Finset.expect_le_expect fun _ _ ↦ Finset.expect_le_expect fun _ _ ↦
    Trace.mono j fun x ↦ ?_
  unfold BinaryMatrix.hit
  split
  next h => rw [ite_eq_left (candidate_valid j _ hj _ h)]
  split <;> norm_num

theorem planted_mono {A B : View k → Prop} (h : ∀ v, A v → B v) :
    plantedMass k A ≤ plantedMass k B := by
  refine Finset.expect_le_expect fun _ _ ↦ Finset.expect_le_expect fun _ _ ↦
    Trace.mono k fun x ↦ ?_
  split
  next ha => rw [ite_eq_left (h _ ha)]
  split <;> norm_num

abbrev MatrixReader := SignedSIS.Mat k → Bits k

theorem matrix_reads (u : MatrixReader k) (n : ℕ)
    (hu : ∀ i, Builds (SignedSIS.inputs k) {fun A ↦ u A i} n) :
    Reads k (u ∘ SignedSIS.matrix k) n := by
  intro i
  have ha := (hu i).subst (SignedSIS.augment k)
  rw [show pull (SignedSIS.augment k) {fun A ↦ u A i} =
    {(fun A ↦ u A i) ∘ SignedSIS.augment k} from Set.image_singleton] at ha
  have hb := (Builds.series (SignedSIS.wiring k) ha).subst (BinaryMatrix.table k)
  rw [show pull (BinaryMatrix.table k) {(fun A ↦ u A i) ∘ SignedSIS.augment k} =
    {((fun A ↦ u A i) ∘ SignedSIS.augment k) ∘ BinaryMatrix.table k} from Set.image_singleton] at hb
  simpa only [zero_add] using! Builds.series (BinaryPublic.wiring k) hb

def matrixStrategy (i : Idx) (t : OutsideBits k → Tag k) (u : OutsideBits k → MatrixReader k) :
    Strategy k :=
  ⟨i,fun _ ↦ Swap.fallback k,t,fun b ↦ u b ∘ SignedSIS.matrix k⟩

def matrixHit (i : Idx) (t : OutsideBits k → Tag k) (u : OutsideBits k → MatrixReader k)
    (v : View k) : Prop :=
  ∃ y, SignedSIS.Solves k v y ∧
    let b := externalBits k (grid k i) (leg k y)
    t b (hiddenBits k (grid k i) (leg k y)) = u b (SignedSIS.matrix k v)

theorem matrix_exposed (i : Idx) (t : OutsideBits k → Tag k) (u : OutsideBits k → MatrixReader k)
    (v : View k) (h : matrixHit k i t u v) : exposed k (matrixStrategy k i t u) v := by
  obtain ⟨y,hy,he⟩ := h
  refine ⟨y,hy,?_⟩
  let s := leg k y
  let b := externalBits k (grid k i) s
  change t b (hiddenBits k (grid k i) s) =
    u b (SignedSIS.matrix k (corrected k v s (Swap.fallback k) i))
  rw [matrix_fixed]
  exact he

theorem matrix_leakage (hl : Hard depth) (B : Polynomial ℕ)
    (I : ∀ j, Fin (prime j ^ 2)) (T : ∀ j, OutsideBits j → Tag j)
    (U : ∀ j, OutsideBits j → MatrixReader j)
    (ht : ∀ j b, BalancedTag (T j b))
    (hu : ∀ j b i, Builds (SignedSIS.inputs j) {fun A ↦ U j b A i} (B.eval j)) :
    negligible (fun j ↦ ENNReal.ofReal (plantedMass j (matrixHit j (I j) (T j) (U j)))) := by
  refine negligible_of_le ?_ (exposed_secure hl B (fun j ↦ matrixStrategy j (I j) (T j) (U j))
    (fun j b ↦ ⟨ht j b,matrix_reads j _ _ (hu j b)⟩))
  exact fun j ↦ ENNReal.ofReal_le_ofReal (planted_mono j (matrix_exposed j _ _ _))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Fragile
