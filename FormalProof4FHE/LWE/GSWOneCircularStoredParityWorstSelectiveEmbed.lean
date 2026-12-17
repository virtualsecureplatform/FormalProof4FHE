import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveBlock

/-! # Circuit security of short relations for the full random code matrix -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Triangle.FreeMask.Extract (size shift binary_cost)
open FormalProof4FHE.BlockBinary
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Rigidity.Public (swap)
open Correction.Affine.Rigidity.Public.Rows.Projection (raw)
open GSWMixedStoredView

open Correction.Affine.Rigidity.Public.Rows.Projection
open Correction.Affine.Rigidity.Public.Rows (Coords)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open IntervalCover.Circuit.Gates.Elimination
variable (k : ℕ)
local notation "N" => dimension k
local notation "D" => size k
local notation "R" => ZMod (modulus k)
local notation "W" => width k
local notation "CType" => Matrix (Fin N) (Fin D) R
local notation "VecN" => Fin N → R


def codeWires : Signals CType :=
  state W (fun t : Fin N × Fin D ↦ fun X : CType ↦ X t.1 t.2)

theorem insert_gates (X : CType) :
    Builds (matrixWires k) (pull (insertBlock k X) (codeWires k)) 0 := by
  have h (t : Fin N × Fin D) :
      Has (matrixWires k) W (fun B ↦ insertBlock k X B t.1 t.2) 0 := by
    by_cases he : t.2.val < depth k
    · simp only [insertBlock,Matrix.of_apply,dite_eq_left he]
      exact entry k _ _
    simp only [insertBlock,Matrix.of_apply,dite_eq_right he]
    exact constant _
  have hc := collect h
  rw [Nat.mul_zero] at hc
  refine (hc.series (Builds.wires ?_)).budget (by decide)
  rintro _ ⟨_,⟨t,rfl⟩,rfl⟩
  exact Or.inr ⟨t,rfl⟩

abbrev RelationSolver (j : ℕ) :=
  Matrix (Fin (dimension j)) (Fin (size j)) (ZMod (modulus j)) → Fin (dimension j) → ZMod (modulus j)

variable (T : RelationSolver k)

def relationOK (C : CType) : Prop :=
  T C ≠ 0 ∧ T C ᵥ* C = 0 ∧ ∀ i, (LatticeCrypto.centeredRepr (T C i)).natAbs ≤ wideRadius k

noncomputable def relationRate :=
  𝔼 C, if relationOK k T C then (1:ℝ) else 0

def embedded (X : CType) (B : Columns k) := pad k (T (insertBlock k X B))

theorem embedded_gates {a : ℕ} (X : CType)
    (ht : ∀ i, Has (codeWires k) W (fun C ↦ T C i) a) (i : Coords k) :
    Has (matrixWires k) W (fun B ↦ embedded k T X B i) a := by
  rcases i with _|i|j
  · exact (constant (0:R)).budget (Nat.zero_le _)
  · have h := (ht i).subst (insertBlock k X)
    unfold pull Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.wires at h
    rw [← Set.range_comp] at h
    exact ((insert_gates k X).series h).budget (by omega)
  exact (constant (0:R)).budget (Nat.zero_le _)

theorem fix_block : ∃ X, relationRate k T ≤
    successOn k (fun B ↦ pure (embedded k T X B)) ($ᵗ Columns k) := by
  let v := fun X ↦ successOn k (fun B ↦ pure (embedded k T X B)) ($ᵗ Columns k)
  obtain ⟨X,_,hx⟩ := Finset.exists_max_image Finset.univ v Finset.univ_nonempty
  refine ⟨X,le_trans ?_ (b := 𝔼 Y, v Y) ?_⟩
  · rw [relationRate,block_mean]
    apply Finset.expect_le_expect
    intro Y _
    unfold v successOn
    rw [PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
    apply Finset.expect_le_expect
    intro B _
    simp only [checkSolution,map_pure,← RandomCheck.indicator,expectation_pure,decide_eq_true_eq]
    split
    next h =>
      rw [embedded,ite_eq_left (pad_solves k Y B _ h.1 h.2.1 h.2.2)]
    split <;> norm_num
  simpa using Finset.expect_le_expect (s := Finset.univ) hx

theorem relation_secure (hs : UniformSIS) (P : Polynomial ℕ) (G : ∀ j, RelationSolver j)
    (hg : ∀ j i, Has (codeWires j) (width j) (fun C ↦ G j C i) (P.eval j)) :
    negligible (fun j ↦ ENNReal.ofReal (relationRate j (G j))) := by
  choose X hx using fun j ↦ fix_block j (G j)
  exact negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal (hx j))
    (hs _ ⟨P,fun j ↦ embedded j (G j) (X j),fun _ ↦ rfl,
      fun j ↦ embedded_gates j _ _ (hg j)⟩)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective
