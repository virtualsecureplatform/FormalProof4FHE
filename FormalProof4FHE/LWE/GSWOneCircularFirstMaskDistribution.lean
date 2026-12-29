import FormalProof4FHE.LWE.GSWOneCircularFirstMaskDigit

/-! # Averaging over the secret and all fresh coins -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.FirstMask
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open Tangent.Twin (fixed)
open Sketch (accept)

/-! ## Complementing the fixed binary coordinate in the quadratic table -/

section

variable {k d n : ℕ}
local notation "R" => ZMod (modulus k)
local notation "Col" => Fin n
local notation "Ys" => Fin n → ZMod (modulus k)
local notation "As" => Restriction.Masks (modulus k) d n
local notation "Tr" => BatchTranscript (ZMod (modulus k)) d n
local notation "Ks" => Bits d
local notation "Test" => BatchTranscript (ZMod (modulus k)) d n → ProbComp Bool

variable (i : Fin d)

def Moves (Z : Ks → Ys) (C : As) := ∀ s, s i = true →
  Z s = Z (Prediction.toggle i s) + binaryEmbed (Prediction.toggle i s) ᵥ* C

def remove (C : As) (X : Tr) : Tr := (X.1 + C,X.2 - X.1 i)

theorem removed (Z : Ks → Ys) (C : As) (hc : Moves i Z C) (s : Ks) (hs : s i = true)
    (f : Ys) (A : As) :
    remove i C (draw s (f + Z s) A) =
      draw (Prediction.toggle i s) (f + Z (Prediction.toggle i s)) (A+C) := by
  have he : binaryEmbed («R» := R) (Prediction.toggle i s) = binaryEmbed s - Pi.single i 1 := by
    funext t
    by_cases h : t = i <;> simp [binaryEmbed,Prediction.toggle,h,hs]
  simp only [remove,draw,Prod.mk.injEq,true_and,vecMul_add]
  rw [hc s hs,he,sub_vecMul A,single_vecMul,one_smul]
  change _ = binaryEmbed s ᵥ* A - A i + _ + _
  abel

theorem remove_shift (C : As) (c : Col) (j : ℕ) (X : Tr) :
    remove i C (X + addBody c j) = remove i C X + addBody c j := by
  simp only [remove,addBody,Prod.fst_add,add_zero,Prod.snd_add,Prod.mk_add_mk]
  exact Prod.ext rfl (by simp only; abel)

theorem clear {Z : Ks → Ys} {C : As} (hc : Moves i Z C) (s : Ks) (hs : s i = true)
    (f : Ys) (c : Col) (j : ℕ) (F : Test) :
    (𝔼 A, change c j (F ∘ remove i C) (draw s (f + Z s) A)) =
      𝔼 A, change c j F (draw (Prediction.toggle i s) (f + Z (Prediction.toggle i s)) A) := by
  refine Fintype.expect_equiv (Equiv.addRight C) _ _ fun A ↦ ?_
  simp only [change,Function.comp_apply,remove_shift,removed i Z C hc s hs]
  rfl

end

section
variable {k d : ℕ} (i : Fin d) (j : ℕ)
local notation "R" => ZMod (modulus k)
local notation "T" => Nat.choose d 2
local notation "Z" => Triangle.signal (n := d) (q := modulus k) j
local notation "V" => Fin d → ZMod (modulus k)

theorem column (c : Fin T) :
    ∃ u : V, ∀ s, s i = true →
      Z s c = Z (Prediction.toggle i s) c + binaryEmbed (Prediction.toggle i s) ⬝ᵥ u := by
  obtain ⟨x,y,hxy,rfl⟩ := Triangle.covers c
  by_cases hx : x = i
  · subst x
    refine ⟨Pi.single y (-(2^j:R)),fun s hs ↦ ?_⟩
    rw [Triangle.signal_rank,Triangle.signal_rank,dotProduct_single]
    simp [binaryEmbed,Prediction.toggle,hxy.ne',hs,mul_comm]
  by_cases hy : y = i
  · subst y
    refine ⟨Pi.single x (-(2^j:R)),fun s hs ↦ ?_⟩
    rw [Triangle.signal_rank,Triangle.signal_rank,dotProduct_single]
    simp [binaryEmbed,Prediction.toggle,hx,hs,mul_comm]
  refine ⟨0,fun s _ ↦ ?_⟩
  simp [Triangle.signal_rank,binaryEmbed,Prediction.toggle,hx,hy]

theorem translation : ∃ C, Moves i Z C := by
  choose u hu using column (k := k) i j
  exact ⟨Matrix.of (fun a c ↦ u c a),fun s hs ↦ funext fun c ↦ hu c s hs⟩

end

/-! ## A signed score identity on the unconditioned source -/

section

variable {k d n : ℕ}
local notation "R" => ZMod (modulus k)
local notation "Ys" => Fin n → ZMod (modulus k)
local notation "As" => Restriction.Masks (modulus k) d n
local notation "Tr" => BatchTranscript (ZMod (modulus k)) d n
local notation "Ks" => Bits d
local notation "Test" => BatchTranscript (ZMod (modulus k)) d n → ProbComp Bool

variable (i : Fin d) (c : Fin n) (j : ℕ)

theorem average (χ : ProbComp R) (Z : Ks → Ys) (F : Test) :
    score (PackedTriangle.source χ Z) F =
      𝔼 s, expectation (ProbComp.sampleIID n χ)
        (fun f ↦ 𝔼 A, accept (F (draw s (f + Z s) A))) := by
  simp only [score,PackedTriangle.source,bind_assoc,LawfulMonad.pure_bind,PartialSearch.event,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  refine Finset.expect_congr rfl fun s _ ↦ ?_
  apply congrArg (expectation _)
  funext f
  exact Fintype.expect_equiv Recycle.rows _ _ fun _ ↦ rfl

noncomputable def delta (χ : ProbComp R) (Z : Ks → Ys) (F : Test) :=
  score (PackedTriangle.source χ Z) F -
    score (PackedTriangle.source χ Z) (F ∘ turn i c j)

theorem filter (hj : j < width k) (χ : ProbComp R) (Z : Ks → Ys) (F : Test) :
    delta i c j χ Z (check i c j F) =
      𝔼 s, if s i then expectation (ProbComp.sampleIID n χ)
        (fun f ↦ 𝔼 A, change c j F (draw s (f + Z s) A)) else 0 := by
  rw [delta,average,average,← Finset.expect_sub_distrib]
  refine Finset.expect_congr rfl fun s _ ↦ ?_
  simp only [← SquaredBias.expectation_sub,Function.comp_apply,← Finset.expect_sub_distrib,
    ← balance.eq_def,active i c j hj]
  cases hs : s i <;> simp [expectation_const]

theorem restore {Z : Ks → Ys} {C : As} (hc : Moves i Z C)
    (hj : j < width k) (χ : ProbComp R) (F : Test) :
    delta i c j χ Z (check i c j F) +
      delta i c j χ Z (check i c j (F ∘ remove i C)) =
      score (PackedTriangle.source χ Z) F -
        score (PackedTriangle.source χ Z) (fun X ↦ F (X + addBody c j)) := by
  rw [filter i c j hj,filter i c j hj,average,average,← Finset.expect_sub_distrib]
  let h := fun (s : Ks) ↦ expectation (ProbComp.sampleIID n χ)
    (fun f ↦ 𝔼 A, change c j F (draw s (f + Z s) A))
  have he : (𝔼 s, if s i then expectation (ProbComp.sampleIID n χ)
        (fun f ↦ 𝔼 A, change c j (F ∘ remove i C) (draw s (f + Z s) A)) else 0) =
      𝔼 s, if s i then 0 else h s := by
    refine Fintype.expect_equiv (Prediction.toggle i) _ _ fun s ↦ ?_
    have ht : Prediction.toggle i s i = !(s i) := by simp [Prediction.toggle]
    cases hs : s i <;> simp only [ht,hs,Bool.not_true,Bool.not_false,ite_true,
      Bool.false_eq_true,ite_false]
    exact congrArg (expectation _) (funext fun f ↦ clear i hc s hs f c j F)
  rw [he,← Finset.expect_add_distrib]
  refine Finset.expect_congr rfl fun s _ ↦ ?_
  simp only [← SquaredBias.expectation_sub,← Finset.expect_sub_distrib]
  change (if s i then h s else 0) + (if s i then 0 else h s) = h s
  cases s i <;> simp

def test (C : As) (F : Test) :=
  Color.mix fun b : Bool ↦ if b then check i c j F else check i c j (F ∘ remove i C)

noncomputable def gap (P : ProbComp Tr) (F : Test) :=
  |score P F - score P (F ∘ turn i c j)|

theorem half (P : ProbComp Tr) (C : As) (F : Test) (g : Tr → Tr) :
    score P (test i c j C F ∘ g) =
      (score P (check i c j F ∘ g) + score P (check i c j (F ∘ remove i C) ∘ g))/2 := by
  let h := fun b : Bool ↦ (if b then check i c j F else check i c j (F ∘ remove i C)) ∘ g
  change score P (Color.mix h) = _
  rw [Tangent.Clique.Direct.Square.mix_score,Fintype.expect_eq_sum_div_card]
  simp [h]

theorem formula {Z : Ks → Ys} {C : As} (hc : Moves i Z C)
    (hj : j < width k) (χ : ProbComp R) (F : Test) :
    2 * gap i c j (PackedTriangle.source χ Z) (test i c j C F) =
    |score (PackedTriangle.source χ Z) F -
      score (PackedTriangle.source χ Z) (fun X ↦ F (X + addBody c j))| := by
  have h := half i c j (PackedTriangle.source χ Z) C F id
  simp only [Function.comp_id] at h
  rw [gap,h,half,← restore i c j hc hj]
  conv_lhs => lhs; rw [← abs_of_pos (by norm_num : (0:ℝ) < 2)]
  rw [← abs_mul]
  congr 1
  unfold delta
  ring

end

end FormalProof4FHE.LWE.GSWOneCircular.FirstMask
