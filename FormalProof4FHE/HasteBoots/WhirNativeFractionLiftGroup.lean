module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionLiftSlot

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionLiftGroup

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

variable (c : Chain s n m) (d : Data s) (v : Lift c d) (start : ℕ)

def portion := ∑ t : Target d, z^(start+(rank d t).val) * coeff a (equation c d v t)

def group (i : Rep d) :=
  ∑ j : Lane d.shape.extra, z^(start + (4+d.shape.extra)*before d.bank i.val.val + j.val) *
    (lift (raw a c d v i j) - lift (a (d.bank.off + i.val.val*(4+d.shape.extra) + j.val)))

theorem gathered : portion a z c d v start = ∑ i : Rep d, group a z c d v start i := by
  rw [portion,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  unfold group
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [position,contribution,add_comm j.val,← Nat.add_assoc]

theorem compress (x : K) (off k : ℕ) :
    (∑ j : Fin 4, z^(k+j.val) * (lift (basis.equivFun x j) - lift (a (off + j.val)))) =
    z^k * (form z x - form z (pad a off)) := by
  simp only [form,pad,LinearEquiv.apply_symm_apply,← Finset.sum_sub_distrib,Finset.mul_sum,
    pow_add,mul_sub,mul_assoc]

variable (uL : Fin 18 → Digest) (uR : Fin 25 → Digest)
local notation "D" => blind uL
local notation "E" => switchBank uR

set_option maxRecDepth 4096
set_option maxHeartbeats 50000

def topWeights (c : Chain L n m) := some (weights z (last c 0) (last c 1))
theorem top (c : Chain L n m) (f : TopValues) (b : Lift c (reset D f))
    (h : Routed c (reset D f) b 16 29000 rotation) (i : Rep (reset D f)) :
    group a z c (reset D f) b start i =
      eval a (slot z (topWeights z c) i.val.val (z^(start + 4*before (D).bank i.val.val))) := by
  unfold group topWeights
  rw [rotate,WhirNativeFractionLiftPhysical.top a uL c f b h i]
  have e : (reset D f).bank.off = 15082 :=
    by
      dsimp only [reset,blind,WhirHonestNativeProjection.data]
      exact WhirNativeFractionTermLayout.topStart
  rw [e]
  exact compress a z (triple a i.val.val (last c 0) (last c 1)) (15082 + i.val.val*4)
    (start+4*before (D).bank i.val.val)

theorem bottom (c : Chain R n m) (f : BottomValues) (b : Lift c (reset E f))
    (h : Routed c (reset E f) b 9 30000 switching) (i : Rep (reset E f)) :
    group a z c (reset E f) b start i =
      eval a (slot z none i.val.val (z^(start + 4*before (E).bank i.val.val))) := by
  unfold group
  rw [switch,WhirNativeFractionLiftPhysical.bottom a uR c f b h i]
  have e : (reset E f).bank.off = 26727 := WhirNativeFractionTermLayout.bottomStart
  rw [e]
  exact compress a z (pad a (30000+i.val.val*4)) (26727 + i.val.val*4)
    (start+4*before (E).bank i.val.val)

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionLiftGroup
