import FormalProof4FHE.LWE.GSWOneCircularSeedSubsetTransform

/-! # Compiler costs from a subset of the lower table -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.SeedSubset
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
open Recycle (rows)
open RoundTriangle (Report maskWidth tail)
open VectorOnly (useRange)

open GSWQuadraticPreimageGSW
open TableSeed (penalty)
open Recycle (mix)
open UpperChoice (Coins)
open ResidueChoice (rateGood)

/-! ## An ordinary-input estimate using a chosen part of the mask table -/

section

variable (m : DimFamily) (k : ℕ)
local notation "d" => m.len k
local notation "M" => count k
local notation "r" => scale k + atRoot k
local notation "e" => tail k
local notation "v" => 2^(scale k + atRoot k)
local notation "a" => width k - (scale k + atRoot k)
local notation "loss" => Reduction.loss (count k) (wideRadius k) (retries k)
local notation "step" => NativeResize.movement (m.len k) (Nat.choose (m.len k) 2)
  (2^(width k - (scale k + atRoot k))) (2^(tail k))
local notation "V" => Recycle.Vec (2^(scale k+atRoot k)) (m.len k)
local notation "H" => Recycle.Col (2^(scale k+atRoot k)) (m.len k)

local notation "z" => 2^(tail k)
local notation "Obs" => Report (2^(maskWidth k)) (2^(2*(scale k + atRoot k))) (m.len k)

local notation "Pair" => RoundCarry.Input m k
local notation "inner" => 2^(tail k + (scale k + atRoot k))
local notation "keys" => Bits (m.len k)
local notation "suffix" => Fin (Nat.choose (m.len k) 2) → ZMod (2^(tail k))
local notation "packAt" => RoundCarry.encodeView m k
local notation "uniform" D:arg => score (GSWOneCircular.ideal (native k) (dimension k)
  (publicSamples k)) D
local notation "lower" => Recycle.Table (Recycle.Vec (2^(tail k + (scale k + atRoot k))) (m.len k))
  (Nat.choose (m.len k) 2)

local notation "cost" => Recycle.cost (Nat.choose (m.len k) 2) (count k)
  (Fintype.card (Recycle.Col (2^(scale k + atRoot k)) (m.len k)))

variable {R L : ℕ}
local notation "pick" => (Fin R ⊕ Fin L) ≃ Fin (Nat.choose (m.len k) 2)
local notation "pre" Y:arg => TableSeed.digits (2^(scale k+atRoot k)) (rows.symm ((Y).1.1))
local notation "aug" Y:arg t:arg => Recycle.pack.symm (NativeTriangle.down (2^(scale k+atRoot k))
  (RoundTriangle.fill t (RoundCarry.encodeView m k Y)))
local notation "priceR" G:arg => Recycle.cost R (count k) (Fintype.card G)
local notation "chargeR" X:arg => UpperScore.charge m k X
local notation "usingTape" s:arg r₀:arg => UpperChoice.draw m k s r₀
local notation "costZ" Z:arg => ResidueChoice.realCost m k Z

def KeepsMask (P : pick) (Z : Pair → Pair) :=
  ∀ (s : keys) (r₀ : Coins m k), Contains (take P (TableSeed.digits v r₀.1))
    (pre (Z (usingTape s r₀))) L

def KeepsJoint (P : pick) (Z : Pair → Pair) :=
  ∀ Y, ∃ σ : Equiv.Perm (suffix), ∀ t : suffix,
    Contains (take P (aug Y (σ t))) (aug (Z Y) t) L

theorem exact_cost (X : lower) :
    chargeR X = (loss step + penalty M (TableSeed.digits v X)) + loss (2^a) := by
  unfold UpperScore.charge TableSeed.realCost
  rw [ResidueChoice.digits]

theorem extract {P : pick} {Z : Pair → Pair} (hz : KeepsMask m k P Z) :
    costZ Z ≤ (loss step + priceR V) + loss (2^a) := by
  have hp : inner = v*z := (pow_add 2 e r).trans (Nat.mul_comm _ _)
  unfold ResidueChoice.realCost
  refine Finset.expect_le Finset.univ_nonempty (fun s _ ↦ ?_)
  simp only [exact_cost,Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty]
  refine add_le_add (add_le_add le_rfl ?_) le_rfl
  have ht := Finset.expect_le_expect (s := Finset.univ) fun r₀ _ ↦
    compare («m» := M) (hz s r₀)
  refine ht.trans ?_
  rw [NativePad.avg_prod]
  simp only [Finset.expect_const Finset.univ_nonempty]
  exact mask_mean hp P

set_option maxHeartbeats 500000 in
theorem augment {P : pick} {Z : Pair → Pair} (hz : KeepsJoint m k P Z) :
    ResidueChoice.fairCost m k Z ≤ priceR H := by
  let F := fun Y : Obs ↦ 𝔼 t : suffix, penalty M
    (take P (Recycle.pack.symm (NativeTriangle.down v (RoundTriangle.fill t Y))))
  have hh := Fintype.expect_equiv
    (RoundCarry.equiv («d» := d) (RoundCarry.mask_split k) (RoundCarry.body_split k))
    (fun X ↦ F (packAt X)) F (fun _ ↦ rfl)
  refine le_trans ?_ (hh.le.trans ((RoundTriangle.uniform («d» := d) (RoundTriangle.output_bits k)
    (fun Y ↦ penalty M (take P (Recycle.pack.symm (NativeTriangle.down v Y))))).le.trans
      (table_mean (RoundTriangle.split k) P)))
  refine Finset.expect_le_expect fun Y _ ↦ ?_
  obtain ⟨σ,hσ⟩ := hz Y
  unfold F
  rw [← Fintype.expect_equiv σ (fun t ↦ penalty M (take P (aug Y (σ t)))) _ (fun _ ↦ rfl)]
  exact Finset.expect_le_expect fun t _ ↦ compare (hσ t)

end

/-! ## Keeping just the low mask and response digits in the designated columns -/

section

variable (m : DimFamily) (k : ℕ)
local notation "r" => scale k + atRoot k
local notation "e" => tail k
local notation "v" => 2^(scale k + atRoot k)
local notation "p" => 2^(maskWidth k)

local notation "Pair" => RoundCarry.Input m k
local notation "inner" => 2^(tail k + (scale k + atRoot k))

variable {R L : ℕ}
local notation "pick" => (Fin R ⊕ Fin L) ≃ Fin (Nat.choose (m.len k) 2)
local notation "usingTape" s:arg r₀:arg => UpperChoice.draw m k s r₀

local notation "smallv" => 2^(scale k + atRoot k - tail k)
local notation "sel" P:arg i:arg => P (Sum.inl i)

def Retains (P : pick) (Z : Pair → Pair) :=
  (∀ Y i j, (((Z Y).1.1 j (sel P i)).val : ZMod v) = ((Y.1.1 j (sel P i)).val : ZMod v)) ∧
  (∀ Y i, (((Z Y).1.2 (sel P i)).val : ZMod smallv) = ((Y.1.2 (sel P i)).val : ZMod smallv))

theorem keep {P : pick} {Z : Pair → Pair} (h : Retains m k P Z) :
    KeepsMask m k P Z ∧ KeepsJoint m k P Z := by
  constructor
  · intro s r₀
    exact direct P _ _ (funext fun i ↦ funext fun j ↦ h.1 (usingTape s r₀) i j)
  intro Y
  refine ⟨Equiv.refl _,fun t ↦ direct P _ _ ?_⟩
  have hp : p = v*inner := (RoundCarry.mask_split k).trans (Nat.mul_comm _ _)
  have hs := UpperChoice.stored hp (pow_add 2 e r) (RoundCarry.body_split k) t
  rw [Equiv.refl_apply,RoundCarry.encodeView,hs (Z Y).1 (Z Y).2,hs Y.1 Y.2]
  funext i
  refine Prod.ext (funext fun j ↦ h.1 Y i j) ?_
  exact congrArg ((↑(t (sel P i)).val : ZMod v) + ·)
    ((NativeTriangle.high_nat (ResidueChoice.split k) _).symm.trans
      ((congrArg (HelperEntropy.high (ResidueChoice.split k)) (h.2 Y i)).trans
        (NativeTriangle.high_nat (ResidueChoice.split k) _)))

end

end FormalProof4FHE.LWE.GSWOneCircular.SeedSubset
