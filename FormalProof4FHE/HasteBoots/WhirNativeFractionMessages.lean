module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionSamples
public import FormalProof4FHE.HasteBoots.WhirNativeFractionMask
import Mathlib.Tactic.LinearCombination

@[expose] public section
/-! Equivalence of the compact, witness-derived cubic and the honest
registered message, including its mask and normalization. -/
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionMessages
open WhirGoldFour (K two)
open WhirGateSteps (Msg horner line)
open WhirGateCubic (Vec cut equality)
open WhirGateMask (Cube)
open WhirLookupRegistration (Setup)
open WhirGkrLayout (Chain Index point maskBase)
open WhirGkrRewind (Level node halves actual oracle)
open WhirNativeFractionTree (Copies)
open WhirNativeFractionPoints (suffix lineSum)
open WhirNativeFractionWeights (weight prior factor splitAt)
open WhirNativeFractionSamples (summary cubic cubicValue batch batchValue summaryValue)
open WhirNativeFractionMask (running term tail blind blindValue averaged)
open WhirOtp (Memory)
open Finset
noncomputable section

/-- Three evaluations relative to zero determine all positive degrees. -/
theorem cubicPositive (p q : Msg)
    (eq : ∀ x, horner p x - horner p 0 = horner q x - horner q 0) :
    p 1 = q 1 ∧ p 2 = q 2 ∧ p 3 = q 3 := by
  have h := eq 1
  have t := eq (-1)
  have u := eq 2
  unfold horner at h t u
  have six : (6 : K) ≠ 0 := by
    have small : (6 : NativeFields.Goldilocks) ≠ 0 := by
      unfold NativeFields.Goldilocks NativeFields.goldilocksModulus
      reduce_mod_char
      decide
    intro zero
    apply small
    apply (algebraMap NativeFields.Goldilocks K).injective
    rw [map_ofNat,map_zero,zero]
  have third : p 3 = q 3 := by
    apply mul_left_cancel₀ six
    linear_combination u - 3*h - t
  have second : p 2 = q 2 := by
    apply mul_left_cancel₀ two
    linear_combination h + t
  exact ⟨by linear_combination h - second - third,second,third⟩

theorem cubicUnique (p q : Msg) (eq : ∀ x, horner p x = horner q x) : p = q := by
  have h : p 0 = q 0 := by simpa [horner] using eq 0
  obtain ⟨h1,h2,h3⟩ := cubicPositive p q (fun x => congrArg₂ _ (eq x) (eq 0))
  funext i
  fin_cases i
  · exact h
  · exact h1
  · exact h2
  · exact h3

variable {n m : ℕ} {s : Setup} (c : Chain s n m) (j : Index s)
  (a : Memory) (t : Level s (j.val+1+1)) (i : Fin (j.val+1))

def unmasked : Msg :=
  let z := (c.layers j).rho
  let r := point c j
  cubic (prior r z i.val) (r i) (batch (c.layers j).alpha (summary r z t i))

def signal (x : Vec (j.val+1)) :=
  equality (point c j) x * ∑ u, actual c j t x u

theorem unmaskedValue (copies : Copies t) (x : K) :
    line (signal c j t) (c.layers j).rho i x = 2^(i.val+1)*horner (unmasked c j t i) x := by
  rw [lineSum,unmasked]
  rw [cubicValue,batchValue]
  simp only [signal,splitAt,summaryValue _ _ _ _ _ copies]
  apply congrArg (_ * ·)
  simp only [actual,WhirGkrLayer.weightP,WhirGkrLayer.weightQ,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  rw [mul_add,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro l _
  ring

def message : Msg :=
  let base := maskBase s j
  let off := base+4+12*i.val
  let prefixValue := running a base (c.layers j).rho i.val
  let constant := prefixValue + 2⁻¹ * tail a (off+12) (3*(j.val-i.val))
  blind a off constant (2^(j.val-i.val)*c.zk) (unmasked c j t i)

theorem messageValue (copies : Copies t) (x : K) :
    line (oracle c j a t) (c.layers j).rho i x =
      2^(i.val+1)*horner (message c j a t i) x := by
  have raw := unmaskedValue c j t i copies x
  unfold line signal at raw
  simp only [line,oracle,sum_add_distrib,raw,← mul_sum,averaged,message,blindValue]
  have size : (2:K)^(j.val+1) = 2^(i.val+1) * 2^(j.val-i.val) := by
    rw [← pow_add,show i.val+1+(j.val-i.val) = j.val+1 by omega]
  rw [size]
  ring

theorem messageExact (copies : Copies t) :
    message c j a t i = WhirHonestLayerMessages.polys c j a t i := by
  apply cubicUnique
  intro x
  apply mul_left_cancel₀ (pow_ne_zero (i.val+1) two)
  rw [← messageValue c j a t i copies]
  exact (WhirHonestLayerMessages.eval _ _ (WhirHonestLayerMessages.degree c j a t) i x).symm

theorem written {r : ℕ} (p : WhirHonestPointers.Plan s r) (flags : WhirHonestChainWriter.Flags s)
    (copies : Copies (WhirHonestChainWriter.leaves c p)) :
    message c j a (WhirGkrRewind.tree (WhirHonestChainWriter.leaves c p) (j.val+1) j.isLt) i =
      ((WhirHonestChainWriter.write c a p flags).layers j).poly i :=
  messageExact c j a _ i (WhirNativeFractionTree.copiesTree _ copies _ j.isLt)

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionMessages
