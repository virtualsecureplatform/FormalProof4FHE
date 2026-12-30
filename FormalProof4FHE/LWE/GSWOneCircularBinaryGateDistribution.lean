import FormalProof4FHE.LWE.GSWOneCircularBinaryGateAlgebra

/-! # Exact averaging over independent plaintext bits -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.BinaryGate
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction hiding fixed
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open IntervalCover (noise radiusAt)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

open StoredParity.Circuit.Correction.Worst.Padding
open FormalProof4FHE.BlockBinary

open FreeSet (aux)

open Tangent.Clique.Direct.Reorder.Block.Fixed Extrapolate
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open OnePairPhase (miss)

section

open IntervalCover (noise radiusAt)
open FreeSet (aux)

variable (k : ℕ)
local notation "Ks" => Bits (aux k)
local notation "trial" s:arg => Tangent.Twin.fixed (narrow (FreeSet.index k)) (Nat.choose (aux k) 2) s
local notation "I" => Fin (aux k)
local notation "R" => ZMod (modulus (FreeSet.index k))
local notation "Row" => (Fin (aux k) → ZMod (modulus (FreeSet.index k))) × ZMod (modulus (FreeSet.index k))
local notation "Map" => IntervalTriangle.Table k → (Fin (aux k) → ZMod (modulus (FreeSet.index k))) ×
  ZMod (modulus (FreeSet.index k))
local notation "Gate" => (Bool × Bool) → ZMod (modulus (FreeSet.index k))
local notation "Plain" => Bool × Bool
local notation "Encode" => (Bool × Bool) → Fin (Nat.choose (aux k) 2) → ZMod (modulus (FreeSet.index k))

noncomputable def fail (s : Ks) (Y : Row) (x : R) : ℝ := if Correct k s Y x then 0 else 1

noncomputable def atInput (L : Encode) (G : Gate) (U : Map) (s : Ks) (x : Plain) :=
  expectation (trial s) fun X ↦ fail k s (U (encrypt k L x X)) (G x)

noncomputable def failure (L : Encode) (G : Gate) (U : Map) :=
  𝔼 s : Ks, 𝔼 x, atInput k L G U s x

theorem conditional (i j : I) {L : Encode} (hl : Linear k L) {G : Gate} (hg : Target k G)
    (r : Plain) (U : Map) (s : Ks) :
    expectation (trial s) (miss k i j (compile k i j L G r U) s) =
      atInput k L G U s (flip r (bits k i j s)) := by
  refine Eq.trans ?_ (law k i j hl r s (fun X ↦
    fail k s (U X) (G (flip r (bits k i j s)))))
  apply congrArg (expectation (trial s))
  funext X
  simp only [miss,compile,fail,good k i j hg]

theorem average (i j : I) {L : Encode} (hl : Linear k L) {G : Gate} (hg : Target k G)
    (U : Map) :
    (𝔼 r, OnePairPhase.error k i j (compile k i j L G r U)) = failure k L G U := by
  simp only [OnePairPhase.error,conditional k i j hl hg,failure]
  rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun s _ ↦ ?_
  exact Fintype.expect_equiv (flip (bits k i j s)) _ _ fun r ↦ by rw [commute r]

theorem fixed (i j : I) {L : Encode} (hl : Linear k L) {G : Gate} (hg : Target k G)
    (U : Map) :
    ∃ r, OnePairPhase.error k i j (compile k i j L G r U) ≤ failure k L G U := by
  obtain ⟨r,_,hr⟩ := Finset.exists_min_image Finset.univ
    (fun r ↦ OnePairPhase.error k i j (compile k i j L G r U)) Finset.univ_nonempty
  refine ⟨r,?_⟩
  rw [← average k i j hl hg]
  exact Finset.le_expect Finset.univ_nonempty hr

end

end FormalProof4FHE.LWE.GSWOneCircular.BinaryGate
