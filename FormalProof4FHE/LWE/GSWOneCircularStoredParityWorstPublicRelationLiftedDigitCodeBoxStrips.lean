import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeBoxColumns

/-! # Disjoint blocks of equal size for the packed experiment -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic (Has)
open PublicRelation.ErrorBits (parity parity_val)
open Correction.Affine (Secret Body)
open Correction.Affine.Digits (active shift payoff rate endpoint)
open Sum (inl inr)
variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "W" => width k
local notation "freshKey" => fixedRealView (p := pub) (native k) (fresh k)

open Disclosure.Selective.Counts
open Triangle.FreeMask.Extract (size)
open FormalProof4FHE.BlockBinary (matrixErrorSampler)
open Correction.Affine (cross)
open Correction.Affine.Rigidity.Public (swap)
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval)
local notation "AType" => Matrix (Fin N) (Fin M) R
local notation "HType" => Matrix (Fin (size k)) (Fin M) R
local notation "sig" => StoredParity.signal (native k) (publicSamples k)
local notation "err" => ProbComp.sampleIID (count k) (fresh k)
local notation "stepSize" => (2 : ZMod (modulus k)) ^ cutoff k
local notation "secrets" => ($ᵗ Secret k)
local notation "Z" => matrixErrorSampler N M (RecursiveQuadraticParameters.narrow k)

open Disclosure.Selective
open Correction.Affine.Rigidity.Public.Rows.Projection (depth)
open Correction.Affine.Lossy (noise)
open LeftoverHash
local notation "D" => size k
local notation "CType" => Matrix (Fin N) (Fin D) R
local notation "Y" => Fin D → R
local notation "Key" => CType × (Fin D → R)
local notation "allCols" => (fun _ : Fin M ↦ true)
local notation "L" => Prod.fst (Correction.Affine.genuine k)
attribute [local instance] response_dim



local notation "Q" => (Fintype.card (Y) : ℝ)
local notation "matrices" => ($ᵗ CType)
local notation "Label" => Fin (capacity k)


local notation "SpaceV" => EuclideanSpace ℝ (Secret k)
local notation "Dcard" => (Fintype.card (Secret k) : ℝ)

open Triangle.FreeMask.Extract.Row (pivot change undo act inverse adjacent)
local notation "targets" => ($ᵗ (Fin D → R))

open Correction.Affine.Digits.Feedback (Plan delta)
open FormalProof4FHE.BlockBinary

open Correction.Affine.Digits.Feedback (step)
open Filter
local notation "Blocks" => List (Finset (Fin N))
local notation "BitsN" => Secret k
local notation "allCount" => Fintype.card (Secret k)
variable (B : Finset (Fin (dimension k)))

open Correction.Affine.Digits.Feedback
open Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)

def strips (w : ℕ) : ℕ → Blocks
  | 0 => []
  | n+1 => (initialBits k ((n+1)*w) \ initialBits k (n*w)) :: strips w n

theorem strips_spec (w n : ℕ) (h : n*w ≤ N) :
    (strips k w n).length = n ∧ (strips k w n).Pairwise Disjoint ∧
    ∀ A ∈ strips k w n, A ⊆ initialBits k (n*w) ∧ A.card = w := by
  induction n with
  | zero => simp [strips]
  | succ n ih =>
    have hm : n*w ≤ (n+1)*w := by rw [Nat.succ_mul]; omega
    obtain ⟨hl,hp,ha⟩ := ih (hm.trans h)
    rw [strips,List.length_cons,hl,List.pairwise_cons]
    refine ⟨rfl,⟨?_,hp⟩,?_⟩
    · intro A hA
      exact Finset.disjoint_left.mpr fun _ hi hj ↦
        (Finset.mem_sdiff.mp hi).2 ((ha A hA).1 hj)
    intro A hA
    rcases List.mem_cons.mp hA with rfl|hb
    · refine ⟨Finset.sdiff_subset,?_⟩
      rw [Finset.card_sdiff_of_subset (initial_mono k _ _ hm),
        initial_card k _ h,initial_card k _ (hm.trans h),Nat.succ_mul]
      omega
    exact ⟨(ha A hb).1.trans (initial_mono k _ _ hm),(ha A hb).2⟩

def boxHeight := Nat.log 2 (scale k) / 2
def blockWidth := 2^boxHeight k * (Counts.charge k + k + 1) + k

theorem vertex_growth : scale k < 4 * (2^boxHeight k)^2 := by
  calc
    _ < 2^(Nat.log 2 (scale k) + 1) := Nat.lt_pow_succ_log_self (by decide) _
    _ ≤ 2^(2*boxHeight k+2) := Nat.pow_le_pow_right (by decide) (by unfold boxHeight; omega)
    _ = _ := by rw [pow_add,mul_comm 2 (boxHeight k),pow_mul]; ring

theorem strips_fit (hk : 31 ≤ k) : boxHeight k * blockWidth k ≤ N := by
  have hh : boxHeight k ≤ 2^boxHeight k := Nat.lt_two_pow_self.le
  have hm : boxHeight k * 2^boxHeight k ≤ scale k := by
    refine (Nat.mul_le_mul_right _ hh).trans ?_
    rw [← pow_add]
    exact (Nat.pow_le_pow_right (by decide) (show boxHeight k + boxHeight k ≤
      Nat.log 2 (scale k) by unfold boxHeight; omega)).trans
        (Nat.pow_log_le_self 2 (by unfold scale; omega))
  have hs : boxHeight k ≤ scale k :=
    (Nat.le_mul_of_pos_right _ (by positivity : 0 < 2^boxHeight k)).trans hm
  have hc := Counts.charge_bound k hk
  have hu : scale k ≤ scale k ^ 4 := Nat.le_self_pow (by decide) _
  unfold blockWidth
  rw [Nat.mul_add,← Nat.mul_assoc]
  calc
    _ ≤ scale k * (scale k ^ 4 + 1) + scale k * k := by gcongr
    _ = scale k * (scale k ^ 4 + scale k) := by unfold scale; ring
    _ ≤ scale k * (scale k ^ 4 + scale k ^ 4) := by gcongr
    _ = N := by
      simp [dimension,RecursiveFeatureBootstrapParameters.dimension,
        RecursiveFeaturePublicKeyParameters.dimension,binaryDimension]
      ring

def concreteBlocks : Schedule k := fun _ _ _ _ _ ↦ strips k (blockWidth k) (boxHeight k)

theorem concrete_room (hk : 31 ≤ k) : enoughRoom k k (concreteBlocks k) := by
  intro H C E e b
  obtain ⟨hl,_,ha⟩ := strips_spec k _ _ (strips_fit k hk)
  apply room_of_width
  unfold concreteBlocks
  intro A hA
  rw [hl,(ha A hA).2]
  exact le_rfl

theorem circular_iff_strips (hl : Hard size) (T A : Polynomial ℕ)
    (plan : ∀ j, Plan j) :
    Circular ↔ ∀ (P : Polynomial ℕ) (F : ∀ j, Guess j),
      (∀ j, Fits j (F j) (P.eval j)) →
      negligible (fun j ↦ ENNReal.ofReal
        (boxRate j (plan j) (F j) (T.eval j) (A.eval j) j (concreteBlocks j))) :=
  circular_iff_boxes hl T A plan id concreteBlocks
    (eventually_atTop.2 ⟨31,fun j hj ↦ concrete_room j hj⟩)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
