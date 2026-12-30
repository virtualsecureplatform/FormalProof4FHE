import FormalProof4FHE.LWE.GSWOneCircularHighWordCarry

/-! # Simulating a double-width equation from its upper word -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.HighWord
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction hiding fixed
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

open StoredParity.Circuit.Correction.Worst.Padding
open FormalProof4FHE.BlockBinary

open TriangleCenter (yes)
open NativeBias (uniform_average)

open TriangleShuffle (masks)

open RadixDrift (sample coins)

/-! ## Averaging over the lower mask and the response pad -/

section
variable {q d : ℕ} [NeZero q]
local notation "Q" => ZMod q
local notation "D" => ZMod (q^2)
local notation "Ks" => Bits d
local notation "V" => Fin d → ZMod q
local notation "W" => Fin d → ZMod (q^2)
local notation "X" => (Fin d → ZMod q) × ZMod q
local notation "Y" => (Fin d → ZMod (q^2)) × ZMod (q^2)

variable (p L r t : ℕ)
local notation "Test" => ((Fin d → ZMod (q^2)) × ZMod (q^2)) → ProbComp Bool

def source (Z : Ks → D) : ProbComp (Y) := do
  let s ← $ᵗ Bits d
  let a ← $ᵗ (Fin d → D)
  let x ← $ᵗ Q
  let e ← coins q L r t
  pure (a,RadixDrift.sum s a (Z s) + HighWord.join x (bump L r p e))

def extra (F : Test) (x : X) : ProbComp Bool := do
  let m ← $ᵗ X
  F (HighWord.lift m x)

theorem evaluate (Z : Ks → D) (F : Test) :
    score (source p L r t Z) F = 𝔼 s, 𝔼 a, 𝔼 x, yes (raw p L r t s a (Z s) x F) := by
  simp only [source,score,bind_assoc,LawfulMonad.pure_bind,PartialSearch.event,raw,yes,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]

theorem add_uniform (s : Ks) (a : W) (z : D) (F : Test) :
    (𝔼 x, yes (clean p L r t s a z (lowSum s a z + x) F)) =
    𝔼 x, yes (clean p L r t s a z x F) :=
  Fintype.expect_equiv (Equiv.addLeft (lowSum s a z)) _ _ fun _ ↦ rfl

theorem fresh (s : Ks) (z : D) (F : Test) :
    (𝔼 a, 𝔼 x, yes (clean p L r t s a z x F)) =
    𝔼 a : V, yes (sample p L r t (extra F) (RadixDrift.equation s (hi z) a)) := by
  rw [← Fintype.expect_equiv (masks.symm : (V) × (V) ≃ (W))
    (fun h ↦ 𝔼 x, yes (clean p L r t s (together h.1 h.2) z x F)) _ (fun _ ↦ rfl),
    NativePad.avg_prod,Finset.expect_comm]
  refine Finset.expect_congr rfl fun a _ ↦ ?_
  unfold sample extra
  rw [yes,probOutput_bind_bind_swap,PartialSearch.event,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card,NativePad.avg_prod]
  simp only [clean,highSum,upper_together]
  rfl

theorem compare (h : 0 < L) (Z : Ks → D) (F : Test) :
    |score (source p L r t Z) F -
      score (RadixDrift.one p L r t (hi ∘ Z)) (extra F)| ≤ Reduction.loss L r t (d+1) := by
  rw [evaluate,RadixDrift.evaluate]
  refine uniform_average _ _ fun s ↦ ?_
  rw [Function.comp_apply,← fresh p L r t s (Z s) F]
  refine uniform_average _ _ fun a ↦ ?_
  rw [← add_uniform p L r t s a (Z s)]
  exact uniform_average _ _ fun x ↦ fixed p L r t h s a (Z s) x F

theorem erase (P : ProbComp (X)) (F : X → ProbComp Bool) :
    score P (extra (F ∘ HighWord.project)) = score P F := by
  simp only [score,extra,PartialSearch.event,Function.comp_apply,project_lift,expectation_const]

theorem projected (h : 0 < L) (Z : Ks → D) (G : X → ProbComp Bool) :
    |score (source p L r t Z) (G ∘ HighWord.project) -
      score (RadixDrift.one p L r t (hi ∘ Z)) G| ≤ Reduction.loss L r t (d+1) := by
  have hh := compare p L r t h Z (G ∘ HighWord.project)
  rwa [HighWord.erase] at hh

def equiv : (X) × (X) ≃ (Y) where
  toFun x := HighWord.lift x.1 x.2
  invFun x := ((lower x.1,lo x.2),HighWord.project x)
  left_inv x := Prod.ext (Prod.ext (lower_together _ _) (lo_join _ _)) (project_lift x.1 x.2)
  right_inv x := Prod.ext (funext fun i ↦ join_parts (x.1 i)) (join_parts x.2)

theorem uniform (F : Test) :
    score ($ᵗ Y) F = score ($ᵗ X) (extra F) := by
  simp only [score,extra,PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card]
  rw [← Fintype.expect_equiv HighWord.equiv (fun h ↦ yes (F (HighWord.lift h.1 h.2)))
    _ (fun _ ↦ rfl),NativePad.avg_prod,Finset.expect_comm]
  rfl

end

/-! ## Joining and projecting the high word use no Boolean gates -/

section
variable {q d : ℕ} [NeZero q]
local notation "Q" => ZMod q
local notation "X" => (Fin d → ZMod q) × ZMod q

variable (p L r t : ℕ)
local notation "Test" => ((Fin d → ZMod (q^2)) × ZMod (q^2)) → ProbComp Bool

open RadixDrift (inputs row)
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
  renaming bit → inputBit, Index → InBit, single → useWire, word → bv
variable {w : ℕ}

omit [NeZero q] in
theorem take (hq : q = 2^w) :
    Builds (inputs (q^2) d (w*2)) (pull HighWord.project (inputs q d w)) 0 := by
  apply Builds.wires
  rintro _ ⟨_,⟨_,⟨⟨i,c,j⟩,rfl⟩,rfl⟩,rfl⟩
  refine ⟨_,⟨(i,c,⟨j.val + w*1,WordPacking.position le_rfl (1 : Fin 2) j⟩),rfl⟩,?_⟩
  funext x
  cases i with
  | none => exact WordPacking.pick_bit hq le_rfl x.2 (1 : Fin 2) j
  | some i => exact WordPacking.pick_bit hq le_rfl (x.1 i) (1 : Fin 2) j

def append (x z : X) : BatchTranscript Q d 2 :=
  (Matrix.of fun i ↦ ![x.1 i,z.1 i],![x.2,z.2])

omit [NeZero q] in
theorem columns (x : X) : Builds (inputs q d w) (pull (append x) (batch q d 2 w)) 0 := by
  have h (i : InBit d 2 w) : Builds (inputs q d w) {inputBit i ∘ append x} 0 := by
    rcases i with ⟨i,c,j⟩
    fin_cases c
    · cases i with
      | none => exact Builds.constant _ ((bv w x.2).getLsbD j.val)
      | some i => exact Builds.constant _ ((bv w (x.1 i)).getLsbD j.val)
    exact useWire (show inputBit (i,1,j) ∘ append x ∈ inputs q d w from
      ⟨_,⟨(i,0,j),rfl⟩,by funext z; cases i <;> rfl⟩)
  unfold pull batch
  rw [← Set.range_comp]
  simpa only [mul_zero,Function.comp_def] using! bank _ h

theorem give (hq : q = 2^w) (x : X) :
    Builds (inputs q d w) (pull (HighWord.lift x) (inputs (q^2) d (w*2))) 0 := by
  have h := (RadixDrift.packing hq (show q^2 = q^2 from rfl)).subst (append x)
  have hh := (columns x).series h
  unfold RadixDrift.inputs pull
  rw [Set.image_image]
  unfold pull at hh
  rw [Set.image_image] at hh
  exact hh

theorem extra_size (hq : q = 2^w) {F : Test} {b : ℕ}
    (hf : Mixture (inputs (q^2) d (w*2)) F b) : Mixture (inputs q d w) (extra F) b := by
  refine OrderRank.choose_size ($ᵗ X) (fun x ↦ F ∘ HighWord.lift x) (fun x ↦ ?_)
  simpa only [zero_add,Function.comp_def] using NativeCoupled.compose _ (give hq x) hf

omit [NeZero q] in
theorem project_size (hq : q = 2^w) {F : X → ProbComp Bool} {b : ℕ}
    (hf : Mixture (inputs q d w) F b) :
    Mixture (inputs (q^2) d (w*2)) (F ∘ HighWord.project) b := by
  simpa only [zero_add,Function.comp_def] using NativeCoupled.compose _ (take hq) hf

end

end FormalProof4FHE.LWE.GSWOneCircular.HighWord
