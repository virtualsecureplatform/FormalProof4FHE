import FormalProof4FHE.LWE.GSWOneCircularPrefixListsSecurity

/-! # Dropping arbitrary rows of an ordinary binary LWE sample -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ShorterLWE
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

open Tangent.Clique.Direct.Flip.Original (size)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open HighWord (hi)

open Tangent.Clique.Direct.Reorder.Block.Fixed Extrapolate GSWQuadraticPreimage

/-! ## Projection to any chosen binary coordinates -/

section
variable {q n m u r w : ℕ} [NeZero q]
variable (η : ProbComp (ZMod q)) (e : Fin u ⊕ Fin r ≃ Fin n)
local notation "R" => ZMod q
local notation "B" => Restriction.Masks q r m
local notation "Big" => BatchTranscript (ZMod q) n m
local notation "Mini" => BatchTranscript (ZMod q) u m
local notation "Test" => BatchTranscript (ZMod q) u m → ProbComp Bool
local notation "tiny" => ($ᵗ (BatchTranscript (ZMod q) u m))
local notation "allRows" => ($ᵗ (BatchTranscript (ZMod q) n m))

def drop (X : Big) : Mini := (((Restriction.masks e).symm X.1).1,X.2)

omit [NeZero q] in
theorem inputs : Builds (batch q n m w)
    (pull (drop (q := q) (m := m) e) (batch q u m w)) 0 := by
  apply Builds.wires
  rintro _ ⟨_,⟨⟨i,j,l⟩,rfl⟩,rfl⟩
  refine ⟨(i.map (fun x ↦ e (.inl x)),j,l),?_⟩
  cases i <;> rfl

omit [NeZero q] in
theorem size {f : Mini → Bool} {a : ℕ} (hf : Builds (batch q u m w) {f} a) :
    Builds (batch q n m w) {f ∘ drop e} a := by
  simpa only [pull,Set.image_singleton,zero_add] using (inputs e).series (hf.subst (drop e))

omit [NeZero q] in
theorem project (b : Bits r) (Y : B) (X : Mini) :
    drop e (BlockLWE.install e b Y X) = (X.1,X.2 + binaryEmbed b ᵥ* Y) := by
  simp [drop,BlockLWE.install]

def empty (r : ℕ) : Bits r := fun _ ↦ false

theorem erase (P : ProbComp Mini) (F : Test) :
    score P (BlockLWE.pad e (empty r) (F ∘ drop e)) = score P F := by
  have he (Y : B) (X : Mini) :
      drop e (BlockLWE.install e (empty r) Y X) = X := by
    rw [project]
    have hz : (binaryEmbed (empty r) : Fin r → R) = 0 := by funext i; simp [empty,binaryEmbed]
    simp [hz]
  simp only [score,BlockLWE.pad,Function.comp_def,he,PartialSearch.event,expectation_const]

theorem fair (F : Test) : score allRows (F ∘ drop e) = score tiny F := by
  rw [BlockLWE.pad_fair e (empty r),erase]

theorem zero (x : Bits u) (F : Test) :
    score (Tangent.Twin.fixed η m (Restriction.join e Bool (x,empty r))) (F ∘ drop e) =
      score (Tangent.Twin.fixed η m x) F := by
  rw [BlockLWE.pad_real η e,erase]

end

/-! ## Omitting an active mask row makes the response uniform -/

section
variable {q n m u r w : ℕ} [NeZero q]
variable (η : ProbComp (ZMod q)) (e : Fin u ⊕ Fin r ≃ Fin n)
local notation "V" => Fin m → ZMod q
local notation "B" => Restriction.Masks q r m

def row (i : Fin r) (z : V) : B := Matrix.of fun j ↦ if j = i then z else 0

omit [NeZero q] in
theorem dot (b : Bits r) (i : Fin r) (hi : b i = true) (z : V) :
    binaryEmbed b ᵥ* row i z = z := by
  funext j
  simp [row,vecMul,dotProduct,ite_apply,mul_ite,binaryEmbed,hi]

theorem shift (b : Bits r) (i : Fin r) (hi : b i = true) (z y : V)
    (f : (V) → ℝ) :
    (𝔼 X : B, f (z + binaryEmbed b ᵥ* X)) = 𝔼 X : B, f (y + binaryEmbed b ᵥ* X) := by
  refine Fintype.expect_equiv (Equiv.addRight (row i (z-y))) _ _ fun X ↦ ?_
  change f _ = f (y + binaryEmbed b ᵥ* (X+row i (z-y)))
  rw [vecMul_add,dot b i hi]
  congr 1
  abel

theorem uniform (b : Bits r) (i : Fin r) (hi : b i = true) (z : V)
    (f : (V) → ℝ) :
    (𝔼 X : B, f (z + binaryEmbed b ᵥ* X)) = 𝔼 y, f y := by
  rw [← Fintype.expect_const (ι := (V)) (𝔼 X : B, f (z + binaryEmbed b ᵥ* X))]
  calc
    _ = 𝔼 y, 𝔼 X : B, f (y + binaryEmbed b ᵥ* X) :=
      Finset.expect_congr rfl fun y _ ↦ shift b i hi z y f
    _ = _ := by
      rw [Finset.expect_comm]
      conv_rhs => rw [← Fintype.expect_const (ι := B) (𝔼 y, f y)]
      exact Finset.expect_congr rfl fun X _ ↦
        Fintype.expect_equiv (Equiv.addRight (binaryEmbed b ᵥ* X)) _ _ fun _ ↦ rfl

end

/-! ## Distribution at every other omitted secret -/

section
variable {q n m u r w : ℕ} [NeZero q]
variable (η : ProbComp (ZMod q)) (e : Fin u ⊕ Fin r ≃ Fin n)
local notation "Test" => BatchTranscript (ZMod q) u m → ProbComp Bool
local notation "tiny" => ($ᵗ (BatchTranscript (ZMod q) u m))

theorem active (x : Bits u) (b : Bits r) (hb : b ≠ empty r) (F : Test) :
    score (Tangent.Twin.fixed η m (Restriction.join e Bool (x,b))) (F ∘ drop e) =
      score tiny F := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hb
  have h : b i = true := by simpa [empty] using hi
  rw [BlockLWE.pad_real η e]
  simp only [score,Tangent.Twin.fixed,BlockLWE.pad,bind_assoc,LawfulMonad.pure_bind,
    Function.comp_def,project,PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card,NativePad.avg_prod]
  refine Finset.expect_congr rfl fun A _ ↦ ?_
  refine (congrArg (expectation _) (funext fun z ↦ ?_)).trans (expectation_const _ _)
  exact uniform b i h _ (fun y ↦ yes (F (A,y)))

end

end FormalProof4FHE.LWE.GSWOneCircular.ShorterLWE
