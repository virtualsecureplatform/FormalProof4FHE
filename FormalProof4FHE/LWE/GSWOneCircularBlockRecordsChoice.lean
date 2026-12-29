import FormalProof4FHE.LWE.GSWOneCircularBlockDiagonalSecurity

/-! # Keeping one candidate block at each response -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.BlockRecords
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open HintRank (dimensionOf)
open BlockDiagonal (table missing price mass Valid)

section
variable (k : ℕ)
local notation "offer" => ViewObserver k
local notation "Y" => Affine.Body k
local notation "Ks" => Bits (dimension k)
local notation "part" T:arg t:arg => IntervalBits.high k T (width (FreeSet.index k)) t
local notation "Plan" => Affine.Body k → Finset (Fin (dimension k)) → ℝ
local notation "Pick" => Affine.Body k → Finset (Fin (dimension k))
local notation "jump" p:arg b:arg s:arg =>
  b + IntervalBits.high k (p b) (width (FreeSet.index k)) s

def Good (D r : ℕ) (F : offer) (p : Pick) (b : Y) :=
  D ≤ (p b).card ∧ dimensionOf (table k F (p b) b) ≤ r

noncomputable def charge (D r : ℕ) (F : offer) (p : Pick) : Plan :=
  fun b T ↦ if Good k D r F p b ∧ T = p b then 1 else 0

theorem valid (D r : ℕ) (F : offer) (p : Pick) :
    Valid k D (charge k D r F p) := by
  intro b T
  unfold charge
  split
  · rename_i h
    exact ⟨zero_le_one,fun _ ↦ h.2.symm ▸ h.1.1⟩
  exact ⟨le_rfl,fun h ↦ (h rfl).elim⟩

theorem paid (D r : ℕ) (F : offer) (p : Pick) :
    price k F (charge k D r F p) ≤ ((1+r:ℕ):ℝ) := by
  refine Finset.expect_le Finset.univ_nonempty fun b _ ↦ ?_
  by_cases h : Good k D r F p b
  · simp only [charge,h,true_and,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',
      Finset.mem_univ,ite_true,Nat.cast_add,Nat.cast_one]
    exact add_le_add le_rfl (Nat.cast_le.mpr h.2)
  simp [charge,h]
  positivity

/-- Failure is measured entirely on uniform b and s. -/
noncomputable def failure (D r : ℕ) (F : offer) (p : Pick) :=
  𝔼 b, 𝔼 s : Ks, if Good k D r F p b ∧ p (jump p b s) = p b then (0:ℝ) else 1

theorem single (D r : ℕ) (F : offer) (p : Pick) (y : Y) (s : Ks) :
    max (1 - mass k (charge k D r F p) y s) 0 ≤
      1 - ∑ T, if p y = T then charge k D r F p (y-part T s) T else 0 := by
  simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  apply max_le
  · apply sub_le_sub_left
    exact Finset.single_le_sum (fun T _ ↦
      (valid k D r F p (y-part T s) T).1) (Finset.mem_univ _)
  unfold charge
  split <;> norm_num

theorem move (D r : ℕ) (F : offer) (p : Pick) (s : Ks) :
    (𝔼 y, ∑ T, if p y = T then charge k D r F p (y-part T s) T else 0) =
      𝔼 b, if Good k D r F p b ∧ p (jump p b s) = p b then (1:ℝ) else 0 := by
  have hh (b : Y) : (∑ T, if p (b+part T s) = T then charge k D r F p b T else 0) =
      if Good k D r F p b ∧ p (jump p b s) = p b then (1:ℝ) else 0 := by
    rw [Finset.sum_eq_single (p b)]
    · by_cases hg : Good k D r F p b <;> simp [charge,hg]
    · intro T _ hT
      simp [charge,hT]
    simp
  simp_rw [← hh]
  rw [Finset.expect_sum_comm,Finset.expect_sum_comm]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  symm
  refine Fintype.expect_equiv (Equiv.addRight (part T s)) _ _ fun b ↦ ?_
  simp only [Equiv.coe_addRight,add_sub_cancel_right]

theorem missing_le (D r : ℕ) (F : offer) (p : Pick) :
    missing k (charge k D r F p) ≤ failure k D r F p := by
  rw [missing,failure,Finset.expect_comm]
  conv_rhs => rw [Finset.expect_comm]
  refine Finset.expect_le_expect fun s _ ↦ ?_
  refine (Finset.expect_le_expect (fun y _ ↦ single k D r F p y s)).trans ?_
  rw [Finset.expect_sub_distrib,move,← Finset.expect_sub_distrib]
  refine Finset.expect_le_expect fun b _ ↦ ?_
  split <;> norm_num

end

end FormalProof4FHE.LWE.GSWOneCircular.BlockRecords
