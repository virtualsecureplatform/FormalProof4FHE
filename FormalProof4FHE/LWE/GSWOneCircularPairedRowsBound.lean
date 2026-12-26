import FormalProof4FHE.LWE.GSWOneCircularPairedRowsMatrix

/-! # Both mask factors from ordinary binary LWE -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.PairedRows

open GSWSelfKey Prediction GSWSampling Security GSWStoredSecurityView
open RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open NativeBias (uniform_average iid_average coins columns row replace)
open Restriction (Masks)
open Sketch (accept)
open BoundedMoment
open Extrapolate (score)
open HelperEntropy (exchange)
open StoredParity.Circuit.Correction.Affine.Lossy.Gates (dotCost rowCost linear shifted)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open PairedCompression (embed SmallEntries)

/-! ## The two matrix experiments meet after regrouping entries -/

section

variable {n d q m w : ℕ} [NeZero q]
local notation "Q" => ZMod q
local notation "Mask" => Masks q n m
local notation "Wide" => Masks q n ((n+1)*m)
local notation "Seeds" => Masks q d ((d+1)*m)
local notation "Thin" => Masks q n ((d+1)*m)
local notation "Side" => Masks q d ((n+1)*m)
local notation "Base" => Masks q d m
open PairedCompression
local notation "Second" => Fin n → Bits d ×
  (Fin ((n+1)*m) → ZMod q) × (Fin ((n+1)*m) → ZMod q)
local notation "nextCoins" => ProbComp.sampleIID n ∘ coins (v := q) d ((n+1)*m)
local notation "Body" => Fin m → ZMod q
local notation "Test" => Masks q n m → Masks q n ((n+1)*m) → ProbComp Bool
local notation "mag" => LatticeCrypto.centeredRepr

theorem error_bound (χ : ProbComp Q) {p : ℕ} (h : ∀ v ∈ support χ, (mag v).natAbs ≤ p)
    (x : Fin n → Bits d × (Body) × (Body))
    (hx : x ∈ support (ProbComp.sampleIID n (coins d m χ))) : SmallEntries (errors x) p := by
  intro i j
  have hs := FiniteProduct.mem_support_fin_mOfFn_apply n _ x hx i
  simp only [coins,mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at hs
  obtain ⟨a,_,e,he,z,_,hz⟩ := hs
  change (mag ((x i).2.1 j)).natAbs ≤ p
  rw [hz]
  exact h _ (FiniteProduct.mem_support_fin_mOfFn_apply m _ e he j)

def initial (F : Test) (a : Base) (y : Second) (_ : Seeds) (U : Thin) :=
  F (pack.symm U).1 (embed (factor y) * across a U + errors y)

def last (F : Test) (B : Mask) (_ : Side) (M : Wide) := F B M

noncomputable def reduced (d : ℕ) (χ : ProbComp Q) (F : Test) :=
  expectation (ProbComp.sampleIID n (coins d ((n+1)*m) χ)) fun y ↦
    𝔼 a : Masks q d m, uniformRows χ (initial F a y)

noncomputable def genuine (F : Test) := 𝔼 B, 𝔼 M, accept (F B M)

theorem last_plain (F : Test) (B : Mask) :
    plain (last (d := d) F B) = 𝔼 M, accept (F B M) := by
  simp only [plain,last,Finset.expect_const Finset.univ_nonempty]

theorem middle (χ : ProbComp Q) (F : Test) :
    (expectation (nextCoins χ) fun y ↦ 𝔼 a, plain (initial F a y)) =
      𝔼 B, binaryRows χ (last (d := d) F B) := by
  simp only [plain,initial,Finset.expect_const Finset.univ_nonempty,
    binaryRows,last,← exchange]
  refine congrArg (expectation _) (funext fun y ↦ ?_)
  let g := fun p : Mask × Side ↦ accept (F p.1 (embed (factor y) * p.2 + errors y))
  have h := Fintype.expect_equiv (acrossEquiv (n := n) (d := d) (q := q) (m := m))
    (fun p ↦ g (acrossEquiv p)) g (fun _ ↦ rfl)
  rw [NativePad.avg_prod,NativePad.avg_prod g] at h
  exact h

end

/-! ## A finite bound for the whole paired mask law -/

section

variable {n d q m w : ℕ} [NeZero q]
local notation "Q" => ZMod q
local notation "Key" => Fin n → Fin d → ZMod q
local notation "Seeds" => Masks q d ((d+1)*m)
local notation "Base" => Masks q d m
open PairedCompression
local notation "firstCoins" => ProbComp.sampleIID n ∘ coins (v := q) d ((d+1)*m)
local notation "nextCoins" => ProbComp.sampleIID n ∘ coins (v := q) d ((n+1)*m)
local notation "Test" => Masks q n m → Masks q n ((n+1)*m) → ProbComp Bool

/-- Each bound is for a single ordinary binary LWE experiment. The
outer rows and all coins of the other stage are fixed in those tests. -/
def FirstBound (d : ℕ) (χ : ProbComp Q) (F : Test) (δ : ℝ) :=
  ∀ (a : Masks q d m) y T i x, LearningWithErrors.realAdvantage
    (binary d ((d+1)*m) χ) (combine (shift T (initial (d := d) F a y)) i x) ≤ δ

def NextBound (d : ℕ) (χ : ProbComp Q) (F : Test) (δ : ℝ) :=
  ∀ B i x, LearningWithErrors.realAdvantage
    (binary d ((n+1)*m) χ) (combine (last (d := d) F B) i x) ≤ δ

theorem reduce_bound (χ : ProbComp Q) (F : Test) {δ : ℝ}
    (h : FirstBound d χ F δ) (h' : NextBound d χ F δ) :
    |reduced d χ F - genuine F| ≤ n*δ + n*δ := by
  refine (abs_sub_le _
    (expectation (nextCoins χ) fun y ↦ 𝔼 a, plain (initial F a y)) _).trans ?_
  refine add_le_add (iid_average _ _ _ (fun y _ ↦ uniform_average _ _ fun a ↦
    shifted_bound χ _ (h a y))) ?_
  rw [middle]
  refine uniform_average _ _ fun B ↦ ?_
  rw [← last_plain (d := d)]
  exact matrix_bound χ _ (h' B)

theorem reduced_eq (χ : ProbComp Q) (F : Test) :
    reduced d χ F = expectation (nextCoins χ) fun y ↦
      𝔼 a : Base, expectation (firstCoins χ) fun x ↦ 𝔼 H : Seeds, 𝔼 X : (Key),
        let Z := compress H a X (factor y) (errors x) (errors y)
        accept (F Z.1 Z.2) := rfl

end

end FormalProof4FHE.LWE.GSWOneCircular.PairedRows
