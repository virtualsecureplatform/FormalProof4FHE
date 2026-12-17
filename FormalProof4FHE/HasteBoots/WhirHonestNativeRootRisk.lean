module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeRootBinding
public import FormalProof4FHE.HasteBoots.WhirHonestNativeDigest

@[expose] public section
/-! Charge all 43 source commitments on the same oracle as their trees. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeRootRisk
open InputIndexedOracle NativeTranscript MeasureTheory
open WhirHonestNativePublic (Trusted)
open WhirHonestNativeDigest (Request commit inputs failure)
open WhirHonestNativeRegistry (witnessRows flags symbols rotation)
open WhirHonestNativeKeys (coefficients borrows blocks commitments install)
open WhirHonestNativeRootBinding (Clean consistent left right)
open WhirHonestNativeSources (Bound)
open WhirPbsRows (Ciphertext)
open NativeRootMessage (Digest)
noncomputable section

variable (t : Trusted) (x y : Ciphertext 728) (lc rc : Digest)

def br (i : Fin 18) : Request :=
  if h : i.val < 16 then
    commit (WhirLiftCache.column lc) (symbols (witnessRows t x y)) 19 le_rfl
      (fun root => WhirLiftCache.bound lc ⟨root,⟨i.val,by omega⟩,23⟩)
  else
    commit (WhirLiftCache.column lc) (symbols (flags t x y)) 19 le_rfl
      (fun root => WhirLiftCache.bound lc ⟨root,⟨i.val-16,by omega⟩,2⟩)

def ks (i : Fin 25) : Request :=
  if h : i.val < 13 then
    commit (fun j => WhirMultiProof.plain rc j) (blocks (coefficients t x y)) 11 (by decide)
      (fun root => WhirMultiProof.bound rc ⟨root,⟨i.val,by omega⟩,15⟩)
  else
    commit (fun j => WhirMultiProof.plain rc j) (blocks (borrows t x y)) 11 (by decide)
      (fun root => WhirMultiProof.bound rc ⟨root,⟨i.val-13,by omega⟩,12⟩)

def all := List.ofFn (br t x y lc) ++ List.ofFn (ks t x y rc)

theorem first (w : World) (i : Fin 18) :
    (br t x y lc i).input w = left t x y w lc i := by
  unfold left br
  simp only [Function.comp_apply,WhirHonestNativeRegistry.sourceSlot]
  split
  · rename_i h
    unfold WhirHonestNativeRegistry.group
    dsimp only
    rw [dite_eq_left (by omega)]
    rfl
  · rename_i h
    unfold WhirHonestNativeRegistry.group
    dsimp only
    rw [dite_eq_right (by omega),dite_eq_right (by omega)]
    exact congrArg (fun j : Fin (2^32) => WhirLiftCache.bound lc
      ⟨WhirHonestNativeRegistry.tree w lc (flags t x y),j,2⟩) (Fin.ext (by dsimp; omega))

theorem second (w : World) (i : Fin 25) :
    (ks t x y rc i).input w = right t x y w rc i := by
  unfold right ks
  simp only [Function.comp_apply,WhirHonestNativeKeys.desc]
  split <;> rfl

theorem clean :
    law {w | ¬ Clean t x y w lc rc} ≤ WhirSeedOrder.risk (2^26) := by
  refine le_trans (measure_mono ?_) (failure (all t x y lc rc) (by simp [all]))
  intro w bad safe
  apply bad
  constructor
  · apply Set.InjOn.mono _ safe
    rintro _ ⟨i,rfl⟩
    exact ⟨br t x y lc i,List.mem_append_left _ (List.mem_ofFn.mpr ⟨i,rfl⟩),
      first t x y lc w i⟩
  · apply Set.InjOn.mono _ safe
    rintro _ ⟨i,rfl⟩
    exact ⟨ks t x y rc i,List.mem_append_right _ (List.mem_ofFn.mpr ⟨i,rfl⟩),
      second t x y rc w i⟩

theorem bound :
    law {w | ¬ Bound (install t w lc rc) x y (rotation t x y w lc) (commitments t x y w rc)} ≤
      1 / 2^460 := by
  refine le_trans (measure_mono ?_) ((clean t x y lc rc).trans ?_)
  · intro w bad h
    exact bad (consistent t x y w lc rc h)
  apply le_of_eq
  rw [WhirSeedOrder.risk,Nat.cast_pow,Nat.cast_ofNat,← mul_div_assoc,
    ENNReal.div_eq_div_iff (by positivity) (by finiteness) (by positivity) (by finiteness),
    ← pow_add,← pow_add,mul_one]

end
end FormalProof4FHE.HasteBoots.WhirHonestNativeRootRisk
