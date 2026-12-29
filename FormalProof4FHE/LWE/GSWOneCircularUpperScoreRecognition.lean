import FormalProof4FHE.LWE.GSWOneCircularUpperScoreCost

/-! # When a replacement has the required upper phase -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.UpperScore
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open Mini.Remix (atRoot smaller)
open NativeTriangle (DimFamily place)
open Recycle (rows encode)
open RoundTriangle (Report maskWidth tail)
open Sketch (accept)
open VectorOnly (useRange)
open RoundCarry (first carry view)

open NativeBias (uniform_average)
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open UpperChoice (Coins draw bottom)
open SparseFlip (real_bound fair_rotation)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe)

section

variable (m : DimFamily) (k : ℕ)
local notation "ok" => atRoot k ≤ k
local notation "q" => modulus k
local notation "loss" => Reduction.loss (count k) (wideRadius k) (retries k)
local notation "DType" => ViewObserver k

local notation "z" => 2^(tail k)

local notation "Pair" => RoundCarry.Input m k
local notation "keys" => Bits (m.len k)
local notation "lower" => Recycle.Table (Recycle.Vec (2^(tail k + (scale k + atRoot k))) (m.len k))
  (Nat.choose (m.len k) 2)
local notation "upper" => Recycle.Table (Recycle.Vec (2^(scale k + atRoot k)) (m.len k))
  (Nat.choose (m.len k) 2)

local notation "rho" => StoredParity.Circuit.Correction.Worst.loss k
local notation "realAvg" D:arg => BareTriangle.realMean k D
local notation "showAt" D:arg Y:arg => accept (RoundCarry.observer m k (SparseFlip.randomize k D) Y)

local notation "trial" Z:arg s:arg r₀:arg => Z (draw m k s r₀)
local notation "prod" s:arg X:arg => carry (2^(scale k+atRoot k)) s (rows X) +
  Triangle.signal («q» := 2^(scale k+atRoot k)) 0 s
local notation "amount" D:arg Z:arg s:arg r₀:arg => UpperChoice.error m k (SparseFlip.randomize k D)
  Z s r₀
local notation "goalDiff" D:arg => |MaskLift.target k D|

def Compatible (X : lower) (Y : Pair) :=
  ∃ s : keys, Y.1 = bottom m k s X ∧ TableShift.phase s Y.2 = prod s X

theorem realization (X : lower) (Y : Pair) :
    Compatible m k X Y ↔ ∃ (s : keys) (A : upper), Y = view z s X A true := by
  constructor
  · rintro ⟨s,hl,hu⟩
    refine ⟨s,rows.symm Y.2.1,Prod.ext hl ?_⟩
    unfold TableShift.phase at hu
    simp only [RoundCarry.view,ite_true,encode,Recycle.batch,Equiv.apply_symm_apply]
    exact Prod.ext rfl (sub_eq_iff_eq_add'.mp hu)
  rintro ⟨s,A,rfl⟩
  refine ⟨s,rfl,?_⟩
  simp only [RoundCarry.view,ite_true,encode,Recycle.batch,TableShift.phase,add_sub_cancel_left]

theorem valid (hk : ok) (X : lower) (Y : Pair) (h : Compatible m k X Y) (D : DType) :
    |showAt D Y - realAvg D| ≤ charge m k X + rho := by
  obtain ⟨s,A,rfl⟩ := (realization m k X Y).mp h
  exact point m k hk s X A D

theorem nonneg (hk : ok) (X : lower) (D : DType) : 0 ≤ charge m k X + rho :=
  (abs_nonneg _).trans (point m k hk (fun _ ↦ false) X (fun _ _ ↦ 0) D)

noncomputable def success (Z : Pair → Pair) (s : keys) (r₀ : Coins m k) : ℝ :=
  if Compatible m k r₀.1 (trial Z s r₀) then 1 else 0

theorem match_bound (hk : ok) (Z : Pair → Pair) (s : keys) (r₀ : Coins m k) (D : DType) :
    success m k Z s r₀ * goalDiff D ≤
      (charge m k r₀.1 + rho) + amount D Z s r₀ := by
  unfold success
  split
  · rename_i h
    rw [one_mul,MaskLift.target,UpperChoice.error,fair_rotation]
    exact (abs_sub_le _ _ _).trans (add_le_add
      (by rw [abs_sub_comm]; exact valid m k hk _ _ h D) le_rfl)
  rw [zero_mul]
  exact add_nonneg (nonneg m k hk _ D) (abs_nonneg _)

end

end FormalProof4FHE.LWE.GSWOneCircular.UpperScore
