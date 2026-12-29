module
public import FormalProof4FHE.HasteBoots.HayateLayer

@[expose] public section
/-!
# The private register and the Fiat–Shamir query

The adversary acts on the visible register. The second factor
is hidden. A challenge query permutes the visible register using
only the answer at its selected address. One example adds the
answer into the designated response register.
-/
namespace FormalProof4FHE.HasteBoots.HayateChallenge

open HayateWave (Wave amp mass cut)
open HayateLayer (Map Step)
open HayateSelection (port)
open Matrix Finset
open scoped Matrix.Norms.L2Operator Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 18000

structure Box (D Y V : Type) where
  select : V → D
  act : (D → Y) → Equiv.Perm V
  localAt : ∀ f g v, f (select v) = g (select v) → act f v = act g v

variable {D Y V H B : Type}

def response [AddGroup Y] (f : D → Y) : Equiv.Perm ((D × Y) × B) where
  toFun z := ((z.1.1,z.1.2 + f z.1.1),z.2)
  invFun z := ((z.1.1,z.1.2 - f z.1.1),z.2)
  left_inv z := by simp
  right_inv z := by simp

def standard [AddGroup Y] (e : V ≃ ((D × Y) × B)) : Box D Y V where
  select v := (e v).1.1
  act f := e.trans ((response f).trans e.symm)
  localAt f g v h := by simp [response,h]

variable [Fintype V] [Fintype H]

def extension (A : Map V) : Map (V × H) where
  apply v i := A.apply (fun x => v (x,i.2)) i.1
  sub u v := by
    funext i
    exact congrFun (A.sub (fun x => u (x,i.2)) (fun x => v (x,i.2))) i.1
  small v := by
    apply Real.sqrt_le_sqrt
    simp only [mass,Fintype.sum_prod_type]
    rw [sum_comm,sum_comm (f := fun i j => ‖v (i,j)‖^2)]
    apply sum_le_sum
    intro j _
    have h := pow_le_pow_left₀ (HayateWave.pos _) (A.small (fun x => v (x,j))) 2
    rwa [HayateWave.square,HayateWave.square] at h

theorem preserves (A : Map V) (p : H → Prop) :
    (extension A).respects (fun i => p i.2) := by
  intro v
  funext i
  have hz : A.apply 0 = 0 := by simpa using A.sub 0 0
  by_cases h : p i.2
  · simp [extension,cut,h]
  change (if p i.2 then _ else 0) = A.apply (fun x => if p i.2 then v (x,i.2) else 0) i.1
  simp only [h,ite_false]
  exact (congrFun hz _).symm

def linear [DecidableEq V] (A : Matrix V V ℂ) (h : ‖A‖ ≤ 1) : Map V where
  apply v := A *ᵥ v
  sub _ _ := mulVec_sub _ _ _
  small := HayateWave.shrink h

def permute (e : Equiv.Perm V) : Map V where
  apply v i := v (e.symm i)
  sub _ _ := rfl
  small v := by
    have eq := Equiv.sum_comp e.symm (fun i => ‖v i‖^2)
    exact (congrArg Real.sqrt eq).le

namespace Box
variable [DecidableEq D] (a : Box D Y V)

def step (after : Map (V × H)) : Step D Y (V × H) where
  address i := a.select i.1
  ask f := extension (permute (a.act f))
  side := after
  atKey f x y v := by
    funext i
    let g := Function.update f x y
    let u := (a.act f).symm i.1
    let w := (a.act g).symm i.1
    change v (w,i.2) - v (u,i.2) =
      port (fun i => a.select i.1) v x (w,i.2) - port (fun i => a.select i.1) v x (u,i.2)
    simp only [port,cut]
    by_cases hu : a.select u = x
    · by_cases hw : a.select w = x
      · simp [hu,hw]
      have same : u = w := by
        apply (a.act f).injective
        rw [a.localAt f g w (by simp [g,hw])]
        exact ((a.act f).apply_symm_apply _).trans ((a.act g).apply_symm_apply _).symm
      exact (hw (same ▸ hu)).elim
    have same : w = u := by
      apply (a.act g).injective
      rw [a.localAt g f u (by simp [g,hu])]
      exact ((a.act g).apply_symm_apply _).trans ((a.act f).apply_symm_apply _).symm
    simp [same,hu]

theorem compatible (after : Map (V × H)) {p : H → Prop} {δ : ℝ}
    (h : after.drift (fun i => p i.2) δ) :
    (a.step after).Compatible (fun i => p i.2) δ :=
  ⟨fun _ => preserves _ _,h⟩

end Box
end
end FormalProof4FHE.HasteBoots.HayateChallenge
