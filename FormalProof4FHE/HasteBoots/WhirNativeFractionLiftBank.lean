module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionLiftGroup

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionLiftBank

open WhirGoldFour (K basis)
open NativeFields (Goldilocks)
open WhirOtp (Memory Terms eval block pad scaled joined eval_scaled eval_block eval_joined)
open WhirStageWeights (eval_append)
open WhirNativeFractionPbsVector (coeff add_eq scale_eq total_eq)
open WhirNativeFractionAuxSplit (term)
open WhirLiftSource (Rep Target Lift Pairs Rows physical merged check equation original entry expand)
open WhirPulled (Lane Vector Source lift base)
open WhirUsedSources (Bank Id source rep)
open WhirGkrTerminal (Data point)
open WhirGkrLayout (Chain)
open WhirLookupRegistration (Setup)
open MatrixFold (Cube foldAll)
open NativeRootMessage (Digest)
noncomputable section

variable {m n p u : ℕ} {s : Setup} (a : Memory) (z : K)

open WhirNativeFractionLiftRoute (Routed Route rotation switching atRow firstRow routeFold routed)
open WhirNativeFractionLiftCoeff (raw lanes)
open WhirNativeFractionLiftDual (dual form pulled)
open WhirNativeFractionGateLocations (L R)
open WhirNativeFractionTermLayout (reset)
open WhirNativeFractionTermNative (TopValues BottomValues)
open WhirHonestNativeSchema (blind switchBank)
open WhirHonestNativeComparisons (br ks)
open WhirNativeFractionMaskRows (geometric)
open ExtensionQuery (coefficients coefficients_encoded evaluate)

open WhirNativeFractionLiftDual (weighted identity added)
open WhirNativeFractionLiftPhysical (last)
open WhirNativeFractionLiftTable (triple)
open WhirNativeFractionLiftRank (Fixed before position)
open WhirStageAllocation (rank)

open WhirNativeFractionLiftSlot (slot Triple weights rotate switch)
open WhirNativeFractionLiftCoeff (contribution)

open WhirNativeFractionLiftGroup (portion gathered group topWeights)
open WhirNativeFractionPbsSlots (coverage)
open WhirLiftSource (Target)
open WhirUsedSources (count)

def visit (b : Bank 0) (z : K) (w : Option Triple) (start : ℕ) (i : Id b) :=
  if rep b i = i then slot z w i.val (z^(start + 4*before b i.val)) else []

def bank (b : Bank 0) (z : K) (w : Option Triple) (start : ℕ) :=
  joined (visit b z w start)

theorem emit (b : Bank 0) (w : Option Triple) (start : ℕ) :
    eval a (bank b z w start) =
      ∑ i : Fixed b, eval a (slot z w i.val.val (z^(start+4*before b i.val.val))) := by
  rw [bank,eval_joined]
  symm
  refine Fintype.sum_of_injective (fun i : Fixed b => i.val) Subtype.val_injective _ _ ?_ ?_
  · intro i outside
    have ne : rep b i ≠ i := fun h => outside ⟨⟨i,h⟩,rfl⟩
    rw [visit,ite_eq_right ne]
    rfl
  · intro i
    rw [visit,ite_eq_left i.property]

variable (uL : Fin 18 → Digest) (uR : Fin 25 → Digest)
local notation "D" => blind uL
local notation "E" => switchBank uR
local notation "BL" => Data.bank D
local notation "BR" => Data.bank E

theorem left (c : Chain L n m) (d : Data L) (v : Lift c d) (j : ℕ)
    (pos : j + Fintype.card (Target d) = 203)
    (h : Routed c d v 16 29000 rotation) (e : ∃ f : TopValues, d = reset D f) :
    portion a z c d v (j+1) = eval a (bank BL z (topWeights z c) (132 + count BL)) := by
  obtain ⟨f,rfl⟩ := e
  have cov : count BL + Fintype.card (Target (reset D f)) = 72 := coverage (reset D f)
  rw [show j+1 = 132 + count BL by omega,gathered,emit a z BL (topWeights z c) (132 + count BL)]
  exact Finset.sum_congr rfl (fun i _ =>
    WhirNativeFractionLiftGroup.top a z _ uL c f v h i)

theorem right (c : Chain R n m) (d : Data R) (v : Lift c d) (j : ℕ)
    (pos : j + Fintype.card (Target d) = 262330)
    (h : Routed c d v 9 30000 switching) (e : ∃ f : BottomValues, d = reset E f) :
    portion a z c d v (j+1) = eval a (bank BR z none (262231 + count BR)) := by
  obtain ⟨f,rfl⟩ := e
  have cov : count BR + Fintype.card (Target (reset E f)) = 100 := coverage (reset E f)
  rw [show j+1 = 262231 + count BR by omega,gathered,emit a z BR none (262231 + count BR)]
  exact Finset.sum_congr rfl (fun i _ =>
    WhirNativeFractionLiftGroup.bottom a z _ uR c f v h i)

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionLiftBank
