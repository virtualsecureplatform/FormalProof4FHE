module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionTermRead

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionTermColumns

open WhirGoldFour (K basis)
open WhirOtp (Memory Terms eval block pad scaled joined eval_scaled eval_block eval_joined)
open WhirStageWeights (eval_append)
open WhirNativeFractionPbsVector (coeff const_eq cell_eq add_eq scale_eq total_eq)
open WhirNativeFractionAuxSplit (term)
open WhirNativeFractionAuxTop (limb)
open WhirNativeFractionAuxInner (parentRow fresh)
open WhirNativeFractionGateLocations (L R leftWidth rightWidth leftPad rightPad)
open WhirNativeFractionAliasTerms (aliasTerms)
open WhirGkrTerminal (Data Test equation offset point challenge req firstBit secondBit)
open WhirTerminalCircuit (Layout Region beginAt)
open WhirGkrLayout (Chain)
open WhirLookupRegistration (Setup)
open WhirLookupLayout (slots)
open WhirTopFraction (Row)
open WhirUsedSources (Bank Id source)
open WhirPulled (Query base pulled)
open WhirHonestNativeSchema (blind switchBank)
open NativeRootMessage (Digest)
open scoped Classical
noncomputable section

variable {m n k h : ℕ} {s t : Setup} (a : Memory) (z : K)

open WhirHonestNativeSlots (lo mark side brColumn ksColumn)
open WhirHonestNativeLookup (brSizes ksSizes)
open WhirNativeFractionTermRead (compress)
open WhirPulled (lift)
variable (p y : K)

def rotation (i : ℕ) :=
  let off := 15082 + 32*(i/9)
  let flag := 15146 + 4*(i/9)
  if i%9 < 8 then
    let x := limb (off + 4*(i%9)) p
    if i%9 < 4 then x ++ limb flag (p*y) else x
  else limb (off+16) (-p) ++ limb (off+20) (-p) ++ limb (off+24) (-p) ++
    limb (off+28) (-p) ++ limb flag p

def switching (i : ℕ) :=
  let off := 26727 + 4*i
  if i = 0 then limb off p ++ limb 26779 (p*y)
  else if i = 12 then limb off p ++ limb (off+48) (p*y)
  else limb off p ++ limb (off+48) (p*y) ++ limb (off+52) (p*y*y)

def operands (rot : Bool) (i : ℕ) :=
  if rot then rotation p y i else switching p y i

theorem switchAt (i : Fin ksSizes.length) :
    p * compress y (fun j => pad a (26727 + 4*j.val)) (ksColumn i) =
      eval a (switching p y i.val) := by
  unfold switching ksColumn
  dsimp only
  split_ifs with e h
  · rw [e]; simp [compress,Fin.sum_univ_succ,limb,eval_append,eval_scaled,eval_block]; ring
  · rw [h]; simp [compress,Fin.sum_univ_succ,limb,eval_append,eval_scaled,eval_block]; ring
  · simp [compress,Fin.sum_univ_succ,limb,eval_append,eval_scaled,eval_block,
      show 26727+4*(12+i.val) = 26727+4*i.val+48 by omega,
      show 26727+4*(13+i.val) = 26727+4*i.val+52 by omega]
    ring

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionTermColumns
