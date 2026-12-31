module
public import FormalProof4FHE.HasteBoots.HayateJointLedger
public import FormalProof4FHE.HasteBoots.HayateSwitchExecute

@[expose] public section
/-! The Joint verifier starts from a single factored equality
tensor and no explicit vector. Its first claims are already reduced by
the independent row scalars. A constant table embeds these scalars in
the recursive view without a second row challenge. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open Wire Wire.Replay HayateDesign PublicCoin NativeFields
open NativeRootMessage (Digest)
open HayateGoldSix (K)
set_option maxRecDepth 12000
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 1024

namespace Verifier

abbrev P (a : Setup) (i : Fin 6) := plan (E := Ext) liveRoots a i

variable {a : Setup} {i : Fin 6} {n : ℕ}

def atPoint (a : Setup) (i : Fin 6) (x : Point i) : Residual Goldilocks (P a i) :=
  ⟨0,1,[equalityTerm x 1],[]⟩

theorem atPoint_finish (a : Setup) (i : Fin 6) (x : Point i) :
    (atPoint a i x).finish = weights i x := by
  funext j
  simp [atPoint,Residual.finish,Residual.tensors,Residual.geometry,Tensor.value,equalityTerm,
    weights,eqWeight,idx,HayateSwitch.bits]
  rfl

def scalar {J : Type} (d : ℕ) (a : J → Ext) : Table J d Ext := fun j _ => a j

theorem collapse_scalar {J : Type} {d : ℕ} (γ : Fin d → Ext) (v : J → Ext) :
    collapse γ (scalar d v) = v := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have eq : fold (scalar (d+1) v) (γ 0) = scalar d v := by
      funext j r
      simp [fold,line,slope,takeBit,scalar]
    rw [collapse,eq,ih]

def firstView (a : Setup) (i : Fin 6) (x : Point i) (v : Scales n Ext)
    (z : Samples i Ext) (r : Answers i n) (mix : Scales n Ext) : View (P a i) :=
  ⟨z,scalar (depth i) (fun j => dot mix (r j)),0,dot mix v,atPoint a i x⟩

def firstWord (a : Setup) (i : Fin 6) (w : Word i n) (mix : Scales n Ext) : (P a i).Columns :=
  scalar (depth i) fun j => dot mix (includeBase w j)

theorem first_dense (x : Point i) (v : Scales n Ext) (z : Samples i Ext)
    (r : Answers i n) (mix : Scales n Ext) (w : Word i n) :
    (firstView a i x v z r mix).dense (firstWord a i w mix) =
      state liveRoots a i (w,x,v) z r mix := by
  simp only [View.dense,firstView,firstWord,Plan.afterFold,atPoint_finish,state]
  erw [collapse_scalar,collapse_scalar]

theorem first_observed {l : Layout n} {api : Backend} {ops : l.Openings}
    {ids : (P a i).Draws} {b : Registry} {keys : List Bytes}
    (auth : l.authenticate (i := i) api ops ids = some keys)
    (seen : ∀ x ∈ keys, b.has x ∧ b.hash x = api.hash x)
    (x : Point i) (v : Scales n Ext) (z : Samples i Ext) (r : Answers i n) (mix : Scales n Ext) :
    (firstView a i x v z r mix).Matches (l.observe (i := i) ops ids mix) ids
      (firstWord a i (l.source i b.cache) mix) := by
  intro j hj
  erw [firstWord,collapse_scalar]
  exact Layout.observed auth seen mix j hj

end Verifier

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
