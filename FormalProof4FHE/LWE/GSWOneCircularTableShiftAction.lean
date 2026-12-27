import FormalProof4FHE.LWE.GSWOneCircularChoiceTableFormula
import FormalProof4FHE.LWE.GSWOneCircularNativeShiftTranslation

/-! # Moving affine changes through the recycled table test -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.TableShift

open GSWSelfKey Prediction GSWSampling Security GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageParameters RecursiveQuadraticParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot smaller)
open Extrapolate (score)
open BoundedMoment
open StoredParity.Circuit (Circular)
open TFHE.NoiseBounds GSWQuadraticPreimageGSW
open NativeBias (uniform_average iid_average)
open HelperEntropy (padding modulus_split high)
open Recycle (encode rows)
open NativeTriangle (realCost correction reader raiseBatch compiled_bound)
open PrecisionGates (twoWidths twoWidths_fits)

open NativeTriangle (down low low_apply move)
open NativeShift (shifted shifted_gates)
open BareTriangle (sample output project projected observer)

/-! ## Linear dependence of the product compiler on the table -/

section

variable {q p u v h l n d o : ℕ} [NeZero q] [NeZero p] [NeZero u] [NeZero v] [NeZero h] [NeZero l]
variable (e : Fin d ⊕ Fin o ≃ Fin n) (g : GSWGadget.Parameters q) (pub a : ℕ)
local notation "M" => errorCount g n pub
local notation "Tri" => BatchTranscript (ZMod p) d (d.choose 2)
local notation "K" => Core.compiler e a g pub

local notation "big" => BatchTranscript (ZMod q) d (d.choose 2)

omit [NeZero q] in
theorem read_add (X Y : big) (i j : Fin d) :
    Triangle.read (X + Y) i j = Triangle.read X i j + Triangle.read Y i j := by
  by_cases h : i = j
  · simp [Triangle.read,h]
  simp [Triangle.read,h,Pi.add_def,add_comm]

omit [NeZero q] in
theorem raise_add (x y : Product.Term q d) :
    Core.raiseTerm e (x+y) = Core.raiseTerm e x + Core.raiseTerm e y := by
  refine Prod.ext ?_ rfl
  funext i
  obtain ⟨j,rfl⟩ := e.surjective i
  cases j <;> simp [Core.raiseTerm,Restriction.join]

omit [NeZero q] in
theorem builder_add (X Y : big) (i j : Fin n) :
    Core.builder e (X+Y) 0 i j = Core.builder e X 0 i j + Core.builder e Y 0 i j := by
  simp only [Core.builder]
  cases e.symm i <;> cases e.symm j <;> simp [read_add,raise_add]

omit [NeZero q] in
theorem scaled_add (j : ℕ) (x y : Product.Term q n) :
    Product.amplify a j (x+y) = Product.amplify a j x + Product.amplify a j y := by
  by_cases h : j < a <;> simp [Product.amplify,h,smul_add,mul_add]

theorem term_add (X Y : big) (c : Fin M) :
    Core.term e (X+Y) a g pub c = Core.term e X a g pub c + Core.term e Y a g pub c := by
  unfold errorCount at c
  refine Fin.addCases (fun _ ↦ ?_) (fun j ↦ ?_) c
  · simp [Core.term,Product.term]
  simp only [Core.term,Product.term,Fin.addCases_right,Product.control]
  cases (fullLayout g n).coordinate j with
  | none => simp
  | some i =>
    by_cases h : i = encryptedIndex g j <;> simp [h,builder_add,scaled_add]

theorem compiler_add (X Y : big) : K (X+Y) = K X + K Y := by
  refine Prod.ext ?_ ?_
  · ext i j
    simp [Core.compiler,term_add]
    rfl
  · funext j
    simp [Core.compiler,term_add]

omit [NeZero q] [NeZero l] in
theorem raised (hl : q = l*p) (X Y : Tri) :
    raiseBatch q l (X+Y) = raiseBatch q l X + raiseBatch q l Y := by
  have hx (a b : ZMod p) : ((l*(a+b).val : ℕ) : ZMod q) =
      ((l*a.val : ℕ) : ZMod q) + ((l*b.val : ℕ) : ZMod q) := map_add (high hl) a b
  apply Prod.ext
  · ext i j
    simp only [raiseBatch,NativeResize.merge,HelperEntropy.join,Matrix.of_apply,
      Prod.fst_add,Matrix.add_apply,hx,Prod.fst_zero,Matrix.zero_apply,ZMod.val_zero,Nat.cast_zero,zero_add]
  · funext j
    simp only [raiseBatch,NativeResize.merge,Prod.snd_add,Pi.add_apply,hx,Prod.snd_zero,Pi.zero_apply,
      ZMod.val_zero,Nat.cast_zero,zero_add]

omit [NeZero l] in
theorem correction_add (hl : q = l*p) (X Y : Tri) :
    correction e g pub a l (X+Y) = correction e g pub a l X + correction e g pub a l Y := by
  simp only [NativeTriangle.correction,raised hl,compiler_add,NativeTriangle.translate,
    Prod.fst_add,Prod.snd_add,neg_add,Prod.mk_add_mk]

end

/-! ## Affine changes carried by the upper digits -/

section

variable {q p u v h l n d o : ℕ} [NeZero q] [NeZero p] [NeZero u] [NeZero v] [NeZero h] [NeZero l]
variable (e : Fin d ⊕ Fin o ≃ Fin n) (g : GSWGadget.Parameters q) (pub a : ℕ)
local notation "M" => errorCount g n pub
local notation "N" => d.choose 2
local notation "P" => ZMod p
local notation "Mask" => Recycle.Table (Recycle.Vec p d) (d.choose 2)
local notation "Body" => Fin (d.choose 2) → ZMod p
local notation "Tri" => BatchTranscript (ZMod p) d (d.choose 2)
local notation "Funs" => BatchTranscript (ZMod q) d (errorCount g n pub) → ProbComp Bool
local notation "W" => UniformInterval.sample q
local notation "mag" => LatticeCrypto.centeredRepr

def phase (s : Bits d) (Z : Tri) : Body := Z.2 - binaryEmbed s ᵥ* Z.1

def ordinary (χ : ProbComp P) (s : Bits d) (z : Body) : ProbComp Tri := do
  let f ← ProbComp.sampleIID N χ
  let A ← $ᵗ Mask
  return encode (binaryEmbed s) A (f + z)

theorem zero (χ : ProbComp P) (s : Bits d) (b : ℕ) :
    ordinary χ s 0 = sample b χ s false := rfl

theorem translation (χ : ProbComp P) (s : Bits d) (Z : Tri) :
    evalDist (ordinary χ s (phase s Z)) =
      evalDist ((fun X ↦ X+Z) <$> ordinary χ s 0) := by
  simp only [ordinary,map_eq_bind_pure_comp,Function.comp_def,bind_assoc,LawfulMonad.pure_bind]
  refine evalDist_bind_congr' _ fun f ↦ ?_
  let E := Equiv.addRight (rows.symm Z.1)
  conv_lhs => rw [← evalDist_bind_bijective_uniform_cross E E.bijective]
  refine evalDist_bind_congr' _ fun A ↦ ?_
  have hm : rows (E A) = rows A + Z.1 := by ext; rfl
  simp only [encode,Recycle.batch,phase,hm,vecMul_add,add_zero]
  apply congrArg evalDist
  apply congrArg pure
  exact Prod.ext rfl (by dsimp; abel)

omit [NeZero v] [NeZero h] in
theorem down_add (hp : p = v*h) (X Y : Tri) :
    down v (X+Y) = down v X + down v Y := by
  apply Prod.ext
  · ext i j
    simp only [down,Prod.fst_add,Matrix.of_apply,Matrix.add_apply,← low_apply hp,map_add]
  · funext j
    simp only [down,Prod.snd_add,Pi.add_apply,← low_apply hp,map_add]

omit [NeZero v] [NeZero h] in
theorem multiple (hp : p = v*h) (b : ℕ) (hb : v ∣ 2^b) (Z : Tri) :
    down v ((2:P)^b • Z) = 0 := by
  have hx : low hp (2^b) = 0 := by
    rw [← show ((2^b : ℕ) : P) = 2^b by simp,map_natCast]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr hb
  refine Prod.ext ?_ ?_
  · ext i j
    change (((((2:P)^b * Z.1 i j).val) : ℕ) : ZMod v) = 0
    rw [← low_apply hp,map_mul,hx,zero_mul]
  funext j
  change (((((2:P)^b * Z.2 j).val) : ℕ) : ZMod v) = 0
  rw [← low_apply hp,map_mul,hx,zero_mul]

omit [NeZero h] [NeZero l] in
theorem transport (hp : p = v*h) (hl : q = l*p) (R t : ℕ) (F : Funs) (Z : Tri)
    (hz : down v Z = 0) (X : Tri) :
    NativeTriangle.test u v (W R t) (correction e g pub a l) F (X+Z) =
      NativeTriangle.test u v (W R t) (correction e g pub a l)
        (move F (correction e g pub a l Z)) X := by
  simp only [NativeTriangle.test,down_add hp,hz,add_zero,correction_add e g pub a hl]
  rw [show move F (correction e g pub a l X + correction e g pub a l Z) =
    move (move F (correction e g pub a l Z)) (correction e g pub a l X) from
      funext (fun _ ↦ congrArg F (add_assoc _ _ _).symm)]

theorem cost (hp : p = v*h) (hq : q = u*v) (hl : q = l*p) {b : ℕ}
    (ha : 2^a = l*2^b) (hb : v ∣ 2^b) (hg : g.base = 2)
    (R t B : ℕ) (hs : ∀ j : Fin g.levels, 2 ^ (j.val - a) * (l*B) ≤ 2^a)
    (χ : ProbComp P) (hf : ∀ x ∈ support χ, (mag x).natAbs ≤ B)
    (F : Funs) (s : Bits d) (Z : Tri) (hz : down v Z = 0) :
    |score (ordinary χ s (phase s Z)) (NativeTriangle.test u v (W R t)
        (correction e g pub a l) F) -
      score (output e g pub R t s false) (move F (correction e g pub a l Z))| ≤
        realCost v u d M R t B a := by
  have ht := BareTriangle.point e g pub a hp hq hl ha hb hg R t B hs χ hf
    (move F (correction e g pub a l Z)) s false
  have hr := SharedRandomness.evalDist_bind_eq_of_evalDist_eq (translation χ s Z)
    (NativeTriangle.test u v (W R t) (correction e g pub a l) F)
  simp only [map_eq_bind_pure_comp,Function.comp_def,bind_assoc,LawfulMonad.pure_bind,
    transport e g pub a hp hl R t F Z hz] at hr
  unfold score
  rw [probOutput_congr rfl hr]
  exact ht

end

end FormalProof4FHE.LWE.GSWOneCircular.TableShift
