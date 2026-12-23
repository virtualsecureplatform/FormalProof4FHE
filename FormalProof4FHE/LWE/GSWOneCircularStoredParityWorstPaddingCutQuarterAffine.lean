import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutQuarterTable

/-! # Simulating all rows with fixed exterior errors -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret)
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate

variable (k : ℕ)

variable {n m d : ℕ}

open Disclosure.Selective.Counts (radixSize)
open TFHE.NoiseBounds
local notation "T" => ZMod (radixSize k * radixSize k)
local notation "NoiseT" => Edge k → T
local notation "N" => dimension k
local notation "E₀" => Fintype.card (Edge k)

local notation "Z" => ZMod (radixSize k)

local notation "D" => radixSize k

open Restriction Extrapolate
open Tangent.Clique.Direct.MaskCell.Block (Dimension.expand Dimension.prep)
open ProbeSpan (Order disclose)
local notation "M₀" => count k
local notation "Q₀" => modulus k
local notation "extBits" => Prediction.Bits (N-d)

open Disclosure.Selective.Counts (ticket_embed share share_lower)
open Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (eventually_small scaled)
local notation "mag" => LatticeCrypto.centeredRepr
local notation "BoxVec" => Fin (Fintype.card (Edge k)) → T

open Tangent.Clique.Direct.Flip.Original (size size_eq)

variable {q : ℕ} [NeZero q]

variable {u : ℕ} [NeZero u]
local notation "PairMasks" => ShortMasks k u × ShortMasks k D
local notation "PairRows" => ShortRows k u × ShortRows k D

local notation "Tr" => ShortRows k (carryMod k) × ShortRows k D
local notation "Src" => carryWires k (carryMod k) (lowLength k) (upperLength k)




namespace Quarter

local notation "Rows" => ShortRows k D
local notation "Tape" => Edge k → Bool × Bool
local notation "Pattern" => Edge k → Bool
local notation "Vertices" => Finset (Fin N)
local notation "Edges" => Finset (Edge k)

variable (U : Finset (Fin (dimension k))) (h : Edge k → Bool) (r : Edge k → Bool × Bool)

def rowTable (S : Edges) (t : Secret k) : Rows := fun j ↦
  let a := j.val.1
  let b := j.val.2
  if j ∈ S then
    (Pi.single a (-bit k (!(r j).2)) + Pi.single b (-bit k (!(r j).1)),
      -(bit k (!(r j).1) * bit k (!(r j).2)))
  else if a ∈ U then
    let F := fun x ↦ target k x (t b) (h j)
    (Pi.single a (F false - F true),F false)
  else
    let F := fun x ↦ target k (t a) x (h j)
    (Pi.single b (F false - F true),F false)

def coins (s : Secret k) : Tape :=
  fun j ↦ twist (s j.val.1) (s j.val.2) (r j)

theorem invert (s : Secret k) : Function.Involutive (fun y ↦ coins k y s) := by
  intro y
  funext j
  exact twice _ _ (y j)

set_option maxHeartbeats 350000 in
omit [NeZero u] in
theorem evaluate (S : Edges) (hh : ∀ j ∈ clique k U, j ∈ S) (s : Secret k) (j : Edge k) (L : ShortRows k u) :
    planValue k (fun _ ↦ rowTable k U h r S (maskOff k U s)) L s j =
      target k (s j.val.1) (s j.val.2) (sample k S h (coins k r s) j) := by
  simp only [planValue,rowTable,sample]
  by_cases hj : j ∈ S
  · simp only [ite_eq_left hj,dotProduct_add,dotProduct_single]
    have hx : decide (coins k r s j = (false,false)) =
        exceptional (r j) (s j.val.1) (s j.val.2) := hit _ _ _
    rw [hx,three,line]
    simp only [bit,binaryEmbed,mul_neg]
    abel
  simp only [ite_eq_right hj]
  by_cases ha : j.val.1 ∈ U
  · have hb : j.val.2 ∉ U := fun hb ↦ hj (hh j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha,hb⟩))
    simp only [ite_eq_left ha,dotProduct_single,maskOff,ite_eq_right hb,binaryEmbed]
    cases s j.val.1 <;> simp
  simp only [ite_eq_right ha,dotProduct_single,maskOff,binaryEmbed]
  cases s j.val.2 <;> simp

omit [NeZero u] in
theorem affine (S : Edges) (hh : clique k U ⊆ S) (s : Secret k) (X : PairRows) :
    move k s (sample k S h (coins k r s)) X =
      respond k (fun _ ↦ rowTable k U h r S (maskOff k U s)) s (deletePair k s X) := by
  refine Prod.ext rfl ?_
  funext j
  refine Prod.ext rfl ?_
  simp only [move,upperTranslate,respond,deletePair,evaluate k U h r S (fun _ hx ↦ hh hx),target,productBit]
  change _ = _ - (bit k (s j.val.1) * bit k (s j.val.2)) + _
  ring

end Quarter

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
