module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionPbsRun
public import FormalProof4FHE.HasteBoots.WhirHonestNativeGates

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionPbsPublic

open WhirGoldFour (K)
open WhirOtp (Memory pad eval eval_block eval_scaled eval_joined)
open WhirStageWeights (eval_append)
open WhirAuxBuilder (Linear constant cell add scale total)
open WhirRadixRows (sub digit)
open WhirPbsEmit (Block Wire source join batch emit equate)
open WhirPbsCompiler (both Layout rounds finish compile)
open WhirPbsRows (State increment convolution Key)
open WhirPbsRotation (rotation difference update bias)
open WhirPbsRelation (Claim)
open NativeFields (goldilocksModulus)
open NativeBlindRotation (Controls)
noncomputable section

variable {m n l : ℕ}

open WhirNativeFractionPbsPower (poly poly_append geo negative segment flat cut)
open WhirNativeFractionPbsVector (coeff vector uniform literals inc_zero delta nextState biased
  concat equation literal flatten twins const_eq scale_eq add_eq)
variable (a : Memory) (z : K)

open WhirNativeFractionPbsEnd (stepRows stepSize stepPoly Public prepend last)

open WhirNativeFractionPbsRun (publicEq result rotations)
open WhirHonestGatePack (pack pair)
open WhirHonestGateLayout (wiring allocate)
open WhirHonestNativeGates (publicDigits)
open WhirPbsHonest (honest Wiring)
open WhirPbsWord (fill)
open NativeFields (Goldilocks)

theorem packed (s : ℕ) (f : Fin n → Wire m) (h : literals f) :
    literals (pack s f) := by
  induction n generalizing s with
  | zero => exact fun i => Fin.elim0 i
  | succ n ih =>
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · obtain ⟨x,hx⟩ := h 0
      rw [pack,Fin.cons_zero,hx]
      exact ⟨x,rfl⟩
    · rw [pack,Fin.cons_succ]
      exact ih _ _ (fun k => h k.succ) j

theorem paired (s : ℕ) (b : Bool) :
    literals (pair s (fun _ _ => (Wire.literal 0 : Wire m)) b (n := n)) := by
  cases b <;> exact packed _ _ (fun _ => ⟨0,rfl⟩)

theorem assigned {f : Fin n → Wire m} (h : literals f) (v : Fin n → Goldilocks) (u : Memory) :
    literals (fun i => fill u (v i) (f i)) := by
  intro i
  obtain ⟨x,r⟩ := h i
  exact ⟨v i,by simp only [r,fill]⟩

theorem publicRows (s : ℕ) (x : Claim) (u : Memory) :
    Public a (honest x u (wiring s x (publicDigits m x.n))) := by
  refine ⟨?_,?_,?_⟩
  · intro j b
    exact assigned (paired _ b) _ _
  · intro j b i
    exact WhirNativeFractionPbsVector.cell_eq a _
  · exact assigned (packed _ _ (fun _ => ⟨0,rfl⟩)) _ _

theorem masked (s : ℕ) (x : Claim) (u : Memory) (nz : x.d ≠ 0) :
    poly z (vector a (compile x (honest x u (wiring s x (publicDigits m x.n))))) =
      result z x.n x.d (rotations x) * pad a 0 :=
  publicEq a z x _ (publicRows a s x u) rfl nz

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionPbsPublic
