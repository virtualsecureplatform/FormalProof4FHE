import FormalProof4FHE.LWE.GSWOneCircularPanelFamilySecurity

/-! # Matrix rank for a stable record on raw stored inputs -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.PanelRecords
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
open FreeSet (amount)
open UniformCharge (eval raw)
open GroupOffsets (reaction)
open UniformCharge (shift)
open PanelFamily (raw_gap)
open CleanTrials (gap)

section
variable (k : ℕ)
local notation "K" => (k+1)
local notation "m" => amount k
local notation "offer" => ViewObserver k
local notation "Obs" => HelperEntropy.Observation k
local notation "Ks" => Bits (dimension k)
local notation "Col" => Fin (count k)
local notation "sets" => PositiveSet.sets k
local notation "Test" => HelperEntropy.Observation k → ℝ
local notation "Family" => ({A // A ∈ PositiveSet.sets k} → ViewObserver k)

noncomputable def checkSet (E : Family) (A : ↥sets) : Test := eval k (E A)

def Stable (E : Family) (f : Test) :=
  ∀ (A : ↥sets) (y : Obs),
    (f (y+shift k A) = f y ∧ ∀ T, checkSet k E T (y+shift k A) = checkSet k E T y) ∨
    (checkSet k E A (y+shift k A) = 0 ∧ checkSet k E A y = 0)

theorem weighted {E : Family} {F : offer} (hs : Stable k E (eval k F))
    (A : ↥sets) :
    reaction k (NativeOrbit.jointly F (E A)) (-ActiveProducts.correction k A.val) =
      gap (raw k) (fun x ↦ eval k F x * checkSet k E A x) := by
  have hh (x : Obs) :
      eval k (NativeOrbit.jointly F (E A)) x = eval k F x * checkSet k E A x :=
    NativeOrbit.agree _ _ _
  rw [raw_gap,gap]
  have hv (x : Obs) :
      eval k (NativeOrbit.jointly F (E A)) (x + shift k A) = eval k F x * checkSet k E A x := by
    rw [hh]
    rcases hs A x with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · rw [h₁,h₂]
    rw [h₁,h₂,mul_zero,mul_zero]
  simp only [hv,hh]

theorem product_rank {E : Family} (F : offer) (h : PanelFamily.Rank k E (K^m)) :
    PanelFamily.Rank k (fun A ↦ NativeOrbit.jointly F (E A)) (K^m) := by
  intro c j X
  let v (a : Ks) := eval k F (X + RowColumn.change k c j a 0)
  have he :
      Matrix.of (PanelFamily.rows k (fun A ↦ NativeOrbit.jointly F (E A)) c j X) =
        Matrix.of (PanelFamily.rows k E c j X) * Matrix.diagonal v := by
    ext A a
    rw [Matrix.mul_diagonal,Matrix.of_apply,Matrix.of_apply,mul_comm]
    exact NativeOrbit.agree _ _ _
  rw [he]
  exact (Matrix.rank_mul_le_left _ _).trans (h c j X)

/-- Count possible records when all mask entries in one column receive
a binary increment at the same digit. The decision may vary freely. -/
def Few {U : Type} (B : Obs → U) :=
  ∀ (c : Col) (j : ℕ) (X : Obs),
    (Finset.univ.image (fun a : Ks ↦ B (X + RowColumn.change k c j a 0))).card ≤ K^m

theorem small_image {U : Type} {B : Obs → U} (hf : Few k B) {E : Family}
    (val : ↥sets → U → ℝ) (he : ∀ A x, eval k (E A) x = val A (B x)) :
    PanelFamily.Rank k E (K^m) := by
  intro c j X
  let f := fun a : Ks ↦ B (X + RowColumn.change k c j a 0)
  let T := Finset.univ.image f
  let b (a : Ks) : T := ⟨f a,Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩
  let L : Matrix (↥sets) T ℝ := Matrix.of fun A i ↦ val A i.val
  let H : Matrix T (Bits (dimension k)) ℝ := Matrix.of fun i a ↦ if i = b a then 1 else 0
  have hh : Matrix.of (PanelFamily.rows k E c j X) = L * H := by
    ext A a
    simp [L,H,Matrix.mul_apply,PanelFamily.rows,he,b,f]
  rw [hh]
  refine (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_le_card_width _).trans ?_)
  rw [Fintype.card_coe]
  exact hf c j X

end

end FormalProof4FHE.LWE.GSWOneCircular.PanelRecords
