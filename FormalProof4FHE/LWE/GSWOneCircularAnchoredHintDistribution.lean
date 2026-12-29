import FormalProof4FHE.LWE.GSWOneCircularAnchoredHintVectors

/-! # Simulating both observations from the same shorter secret -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.AnchoredHint
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
open Extrapolate (score)
open TFHE.NoiseBounds
open Mini.Remix (atRoot smaller)
open NativeTriangle (DimFamily)
open Recycle (rows encode)
open PrecisionGates (twoWidths twoWidths_fits)
open AlternatingHint (hint answer)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Shared.Bridge (prefix_law firstCols)
open GSWQuadraticPreimage (splitEquiv)

/-! ## An ordinary batch and an extra leading mask row -/

section

variable (i : ℕ) {d n : ℕ}
local notation "Mask" => Matrix (Fin d) (Fin n) (ZMod (modulus i))
local notation "Body" => Fin n → ZMod (modulus i)
local notation "Ord" => BatchTranscript (ZMod (modulus i)) d n
local notation "Big" => BatchTranscript (ZMod (modulus i)) (d+1) n
local notation "Er" => Fin n → Associated.Tape i
local notation "bits" s:arg => binaryEmbed (R := ZMod (modulus i)) s
local notation "N" => Nat.choose (d+1) 2
local notation "Z" => BatchTranscript (ZMod (modulus i)) (d+1) (Nat.choose (d+1) 2)
local notation "narrowAt" u:arg s:arg => Tangent.Twin.fixed (narrow i) u s

def fromCoins (s : Bits d) (A : Mask) (t : Er) : Ord :=
  (A,(bits s) ᵥ* A + Associated.fill i n t)

theorem fixed_mean (s : Bits d) (F : Ord → ℝ) :
    expectation (narrowAt n s) F = 𝔼 A, 𝔼 t, F (fromCoins i s A t) := by
  simp only [Tangent.Twin.fixed,Span.bind_E,expectation_pure,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  refine Finset.expect_congr rfl fun A _ ↦ ?_
  rw [← expectation_congr_evalDist (Associated.iid i n),expectation_map,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  rfl

theorem leading (s : Bits d) (F : Big → ℝ) :
    expectation (narrowAt n (attachOne s)) F =
      𝔼 a : Body, expectation (narrowAt n s) (fun y ↦ F (extend a y)) := by
  rw [fixed_mean,change]
  simp only [fixed_mean,fromCoins,push]

theorem table (b : ℕ) (s : Bits d) (F : Z → ℝ) :
    expectation (BareTriangle.sample b (narrow i) (attachOne s) false) F =
      𝔼 a, expectation (narrowAt N s) (fun y ↦ F (extend a y)) := by
  rw [← leading]
  simp only [BareTriangle.sample,Tangent.Twin.fixed,Span.bind_E,expectation_pure,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card,
    Bool.false_eq_true,ite_false,add_zero]
  rw [← expectation_congr_evalDist (Associated.iid i N),expectation_map,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  rw [Finset.expect_comm]
  refine Fintype.expect_equiv rows _ _ fun A ↦ ?_
  simp only [← expectation_congr_evalDist (Associated.iid i N),expectation_map,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  rfl

end

/-! ## The second ordinary batch gives the unshifted linear observations -/

section

variable (i : ℕ) {d n : ℕ}
local notation "Mask" => Matrix (Fin d) (Fin n) (ZMod (modulus i))
local notation "bits" s:arg => binaryEmbed (R := ZMod (modulus i)) s
local notation "N" => Nat.choose (d+1) 2
local notation "Z" => BatchTranscript (ZMod (modulus i)) (d+1) (Nat.choose (d+1) 2)
local notation "Box" => Fin (Nat.choose (d+1) 2) →
  Matrix (Fin (d+1)) (Fin (d+1)) (ZMod (modulus i))
local notation "Col" => Matrix (Fin d) (Fin (Nat.choose (d+1) 2)) (ZMod (modulus i))
local notation "F₀" => Fin (Nat.choose (d+1) 2) → Associated.Tape i
local notation "R₀" => Fin (Nat.choose (d+1) 2) → Fin (d+1) → Associated.Tape i
local notation "G₀" => Matrix (Fin d) (Fin (Nat.choose (d+1) 2)) (Associated.Tape i)
local notation "narrowAt" u:arg s:arg => Tangent.Twin.fixed (narrow i) u s

def separate (d n : ℕ) (R : Type) :
    Matrix (Fin d) (Fin n) R × (Fin n → R) ≃ (Fin n → Fin (d+1) → R) where
  toFun x c := Fin.cons (x.2 c) (fun j ↦ x.1 j c)
  invFun t := (of fun j c ↦ t c j.succ,fun c ↦ t c 0)
  left_inv x := by
    refine Prod.ext ?_ rfl
    ext a c
    simp
  right_inv x := by
    funext c a
    refine Fin.cases rfl (fun j ↦ ?_) a
    simp

def extra (G : Matrix (Fin d) (Fin n) (Associated.Tape i)) : Mask :=
  of fun a c ↦ Associated.draw i (G a c)

def tape (e : R₀) := fun c ↦ Associated.fill i (d+1) (e c)

theorem tape_law (G : G₀) (v : F₀) :
    tape i (separate d N _ (G,v)) = headRow (Associated.fill i N v) (extra i G) := by
  funext c j
  refine Fin.cases rfl (fun z ↦ ?_) j
  simp [tape,separate,headRow,extra,Associated.fill]

def observation (b : ℕ) (s : Bits d) (T : Box) (e : R₀) : Z :=
  hint b (fun _ ↦ false) T (attachOne s) (tape i e) false

theorem average_observation (b : ℕ) (s : Bits d) (F : Z → ℝ) (e : R₀) :
    (𝔼 T, F (observation i b s T e)) =
      𝔼 A : Col, F (rows (headRow ((bits s) ᵥ* A) (-A) + tape i e),0) := by
  have h := average (p := modulus i) (n := N) s (fun V ↦ F (rows (V + tape i e),0))
  have he (T : Box) : observation i b s T e = (rows (raw s T + tape i e),0) := by
    unfold observation AlternatingHint.hint
    refine Prod.ext ?_ rfl
    apply congrArg rows
    funext c
    simp only [answer,AlternatingHint.matrix,
      Bool.false_eq_true,ite_false,add_zero,raw,Pi.add_apply]
  simp_rw [he]
  exact h

theorem high (b : ℕ) (s : Bits d) (F : Z → ℝ) :
    (𝔼 T, 𝔼 e, F (observation i b s T e)) =
      𝔼 G : G₀, expectation (narrowAt N s) (fun y ↦ F (conceal (extra i G) y)) := by
  rw [Finset.expect_comm]
  simp_rw [average_observation]
  let K := fun e : R₀ ↦ 𝔼 A : Col, F (rows (headRow ((bits s) ᵥ* A) (-A) + tape i e),0)
  rw [← Fintype.expect_equiv (separate d N (Associated.Tape i))
      (fun x ↦ K (separate d N _ x)) K (fun _ ↦ rfl),NativePad.avg_prod]
  refine Finset.expect_congr rfl fun G _ ↦ ?_
  simp only [K,tape_law,conceal_add,fixed_mean,fromCoins]
  exact Finset.expect_comm _ _ _

end

/-! ## The joint law in both ordinary-challenge branches -/

section

variable (i : ℕ) {d n : ℕ}
local notation "N" => Nat.choose (d+1) 2
local notation "Y" => BatchTranscript (ZMod (modulus i)) d (Nat.choose (d+1) 2)
local notation "Z" => BatchTranscript (ZMod (modulus i)) (d+1) (Nat.choose (d+1) 2)
local notation "G₀" => Matrix (Fin d) (Fin (Nat.choose (d+1) 2)) (Associated.Tape i)
local notation "narrowAt" u:arg s:arg => Tangent.Twin.fixed (narrow i) u s
local notation "Out" => BatchTranscript (ZMod (modulus i)) (d+1) (Nat.choose (d+1) 2) ×
  BatchTranscript (ZMod (modulus i)) (d+1) (Nat.choose (d+1) 2)
local notation "Extra" => Fin (Nat.choose (d+1) 2) → ZMod (modulus i)

def trial (b : ℕ) (s : Bits d) (actual : Bool) : ProbComp Z :=
  if actual then BareTriangle.sample b (narrow i) (attachOne s) false else $ᵗ Z

def short (s : Bits d) (actual : Bool) : ProbComp Y :=
  if actual then narrowAt N s else $ᵗ Y

theorem low (b : ℕ) (s : Bits d) (act : Bool) (F : Z → ℝ) :
    expectation (trial i b s act) F =
      𝔼 a, expectation (short i s act) (fun x ↦ F (extend a x)) := by
  cases act
  · simp only [trial,short,Bool.false_eq_true,ite_false,
      SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
    exact uniform F
  exact table i b s F

noncomputable def simulated (s : Bits d) (act : Bool) (a : Extra) (G : G₀)
    (F : Out → ℝ) :=
  expectation (narrowAt N s) fun y ↦
    expectation (short i s act) fun x ↦ F (extend a x,conceal (extra i G) y)

noncomputable def experiment (b : ℕ) (s : Bits d) (act : Bool) (F : Out → ℝ) :=
  𝔼 T, 𝔼 e, expectation (trial i b s act) fun x ↦ F (x,observation i b s T e)

theorem both (b : ℕ) (s : Bits d) (act : Bool) (F : Out → ℝ) :
    experiment i b s act F = 𝔼 G, 𝔼 a, simulated i s act a G F := by
  let H := fun z : Z ↦ expectation (trial i b s act) fun x ↦ F (x,z)
  refine (high i b s H).trans ?_
  refine Finset.expect_congr rfl fun G _ ↦ ?_
  unfold H
  simp_rw [low]
  exact HelperEntropy.exchange _ _

end

section

variable {m : DimFamily} (k : ℕ)
local notation "b" => width (atRoot k) - 2 * scale k
local notation "Pair" => NativeTriangle.Table m k × NativeTriangle.Table m k
local notation "Tr" => NativeTriangle.Table m k

theorem common (s : Bits (m.len k)) (act : Bool) (F : Pair → ProbComp Bool) :
    score (AlternatingHint.fixed m k s false act) F =
      𝔼 T : AlternatingHint.Source m k, 𝔼 e, expectation
        (if act then BareTriangle.view m k s false else $ᵗ Tr) fun y ↦
          Pr[= true | F (y,AlternatingHint.hint b (fun _ ↦ false) T s
            (AlternatingHint.fill m k e) false)].toReal := by
  unfold score
  rw [← probOutput_congr rfl (SharedRandomness.evalDist_bind_eq_of_evalDist_eq
    (AlternatingHint.sample m k s false act).symm F)]
  cases act <;> simp only [ite_true,Bool.false_eq_true,ite_false,bind_assoc,
    LawfulMonad.pure_bind,PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card,NativePad.avg_prod] <;> rfl

end

end FormalProof4FHE.LWE.GSWOneCircular.AnchoredHint
