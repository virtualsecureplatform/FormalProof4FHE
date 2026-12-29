import FormalProof4FHE.LWE.GSWOneCircularExactSampleSecurity

/-! # A triangular table with a chosen set of exact responses -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.TaggedExact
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

open FirstParity (given)

open ResponsePad (translated)

open FirstSample (put cut)
open Sketch (accept)

open FirstMask (draw)

/-! ## Marking positions for exact responses without modifying their tags -/

section

variable {k d n : ℕ}
local notation "R" => ZMod (modulus k)
local notation "Ys" => Fin n → ZMod (modulus k)
local notation "As" => Restriction.Masks (modulus k) d n
local notation "Tr" => BatchTranscript (ZMod (modulus k)) d n
local notation "Ks" => Bits d
local notation "Test" => BatchTranscript (ZMod (modulus k)) d n → ProbComp Bool
local notation "V" => Fin d → ZMod (modulus k)

variable (χ : ProbComp (ZMod (modulus k))) (Z : Bits d → Fin n → ZMod (modulus k))
local notation "SetC" => Finset (Fin n)
local notation "errs" => ProbComp.sampleIID n χ
local notation "theMask" => Restriction.Masks (modulus k) d n
variable (T : Finset (Fin n)) (c : Fin n)

def erase (T : SetC) (f : Ys) : Ys := fun j ↦ if j ∈ T then 0 else f j

def table (s : Ks) : ProbComp Tr := do
  let A ← $ᵗ theMask
  let f ← errs
  pure (draw s (erase T f + Z s) A)

theorem formula (s : Ks) (F : Test) :
    score (table χ Z T s) F =
      𝔼 A : As, expectation errs (fun f ↦ accept (F (draw s (erase T f + Z s) A))) := by
  simp only [score,table,bind_assoc,LawfulMonad.pure_bind,PartialSearch.event,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card,Sketch.accept]

theorem empty (s : Ks) (F : Test) : score (table χ Z ∅ s) F = score (given χ Z s) F := by
  rw [formula,TableParity.fixed_score]
  simp only [show erase (∅:SetC) = (id : Ys → Ys) by funext f j; simp [erase],id_eq]

theorem put_back (s : Ks) (f : Ys) (A : As) (a : V) (e : R) :
    put c (cut c (draw s (erase T f + Z s) A)) a (binaryEmbed s ⬝ᵥ a + e + Z s c) =
      draw s (Function.update (erase T f) c e + Z s) (A.updateCol c a) := by
  refine Prod.ext ?_ (funext fun j ↦ ?_)
  · ext u t
    by_cases h : t = c <;> simp [put,cut,draw,h,updateCol_ne]
  by_cases h : j = c <;> simp [put,cut,draw,h,vecMul,updateCol_ne,add_assoc]

theorem erase_more (f : Ys) :
    Function.update (erase T f) c 0 = erase (insert c T) f := by
  funext j
  by_cases hj : j = c <;> simp [hj,erase]

theorem unused (hc : c ∉ T) (f : Ys) (e : R) :
    Function.update (erase T f) c e = erase T (Function.update f c e) := by
  funext j
  by_cases hj : j = c <;> simp [hj,erase,hc]

end

/-! ## Refreshing the mask and error at a selected pair -/

section

variable {k d n : ℕ}
local notation "R" => ZMod (modulus k)
local notation "As" => Restriction.Masks (modulus k) d n
local notation "Ks" => Bits d
local notation "Test" => BatchTranscript (ZMod (modulus k)) d n → ProbComp Bool
local notation "V" => Fin d → ZMod (modulus k)

variable (χ : ProbComp (ZMod (modulus k))) (Z : Bits d → Fin n → ZMod (modulus k))
local notation "errs" => ProbComp.sampleIID n χ
variable (T : Finset (Fin n)) (c : Fin n)
local notation "tag" s:arg => Z s c
local notation "form" s:arg a:arg => binaryEmbed s ⬝ᵥ a

def ask (η : ProbComp R) (s : Ks) (F : Test) : Test :=
  FirstSample.next c η s (translated c (Z s c) F) ∘ cut c

theorem noisy (hc : c ∉ T) (s : Ks) (F : Test) :
    score (table χ Z T s) (ask Z c χ s F) = score (table χ Z T s) F := by
  rw [formula,formula]
  simp only [ask,Function.comp_apply,FirstSample.next,translated,ResponsePad.rotate,
    Sketch.accept,PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card,put_back,unused T c hc]
  simp only [HelperEntropy.exchange errs]
  have he (A : As) (a : V) := NativeHold.refresh_error χ c
    (fun f ↦ Pr[= true | F (draw s (erase T f+Z s) (A.updateCol c a))].toReal)
  simp_rw [he]
  exact FirstSample.refresh c
    (fun A ↦ expectation errs fun f ↦ Pr[= true | F (draw s (erase T f+Z s) A)].toReal)

theorem exact_response (s : Ks) (F : Test) :
    score (table χ Z T s) (ask Z c (pure 0) s F) = score (table χ Z (insert c T) s) F := by
  rw [formula,formula]
  simp only [ask,Function.comp_apply,FirstSample.next,LawfulMonad.pure_bind,translated,
    ResponsePad.rotate,Sketch.accept,PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card,put_back,erase_more,HelperEntropy.exchange errs]
  exact FirstSample.refresh c
    (fun A ↦ expectation errs fun f ↦ Pr[= true | F (draw s (erase (insert c T) f+Z s) A)].toReal)

theorem asking (η : ProbComp R) (s : Ks) (F : Test) :
    score (table χ Z T s) (ask Z c η s F) =
      expectation (table χ Z T s) fun X ↦ expectation η fun e ↦
        𝔼 a : V, accept (F (put c (cut c X) a (form s a + e + tag s))) := by
  simp only [score,ask,Function.comp_apply,FirstSample.next,translated,
    ResponsePad.rotate,Sketch.accept,PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card,HelperEntropy.exchange η]

end

end FormalProof4FHE.LWE.GSWOneCircular.TaggedExact
