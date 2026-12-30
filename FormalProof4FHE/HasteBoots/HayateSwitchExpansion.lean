module
public import FormalProof4FHE.HasteBoots.HayateSwitchResidual

@[expose] public section
/-! Expand each sampled equality polynomial and projected column into the exact terms added by the residual verifier. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch
open Finset Module HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open Plan
variable {B E : Type} [Field B] [Field E] [Algebra B E] {m k n w : ℕ}

def equalityTerm (z : Fin m → E) (x : E) : Tensor m E :=
  ⟨x,fun i => low (z i)⟩

theorem sample_coeff (z : Fin m → E) (x : E) (j : Fin k) :
    (equalityTerm z x).value j.val = x * represent (point bits z) j := by
  unfold represent point
  simp [Tensor.value,equalityTerm,LinearMap.sum_apply,Pi.single_apply,
    HayateAffineFold.basis]
  left
  refine prod_congr rfl fun i _ => ?_
  change low (z i) (bits j i) = _
  cases bits (m := m) j i <;> simp [low]

def window (g : B) (a : Fin n → Fin w → B) (i : Fin n) (x : E) : List (Power B E) :=
  ⟨g^i.val,x⟩ :: List.ofFn fun u : Fin w =>
    ⟨g^((i.val+1+u.val)%n),x * algebraMap B E (a i u)⟩

theorem window_coeff (g : B) (a : Fin n → Fin w → B) (i : Fin n) (x : E) (j : Fin k) :
    ((window g a i x).map (fun u => u.value j.val)).sum =
      x * represent (lifted g a i) j := by
  simp [window,Power.value,represent,lifted,projected,row_apply,
    LinearMap.sum_apply,Pi.single_apply,List.map_ofFn,List.sum_ofFn,mul_sum,mul_add,mul_assoc]
  refine sum_congr rfl fun u _ => ?_
  rw [Algebra.smul_def,mul_left_comm]

theorem sum_flat {U V : Type} (s : List U) (f : U → List V) (g : V → E) :
    ((s.flatMap f).map g).sum = (s.map fun i => ((f i).map g).sum).sum := by
  induction s <;> simp_all

structure Encoding (B : Type) [Field B] {E : Type} [Field E] [Algebra B E] (p : Plan E) where
  width : ℕ
  g : B
  a : p.Col → Fin width → B
  column : p.C = lifted g a
  index : p.e = bits
  length : p.k = 2^p.m

namespace Encoding
variable {p : Plan E}

def ood (s : p.State) (ids : p.Draws) (β : p.Coeff ids) :=
  List.ofFn fun j => equalityTerm (s.z j) (β (some (.inl j)))

def columns (f : Encoding B p) (ids : p.Draws) (β : p.Coeff ids) : List (Power B E) :=
  let e := (picks ids).orderIsoOfFin rfl
  (List.ofFn e).flatMap fun i => window f.g f.a i.val (β (some (.inr i)))

theorem column_terms (f : Encoding B p) (ids : p.Draws) (β : p.Coeff ids) (j : p.Input) :
    Residual.geometry (p := p) (f.columns ids β) j =
      ∑ i : ↥(picks ids), β (some (.inr i)) * represent (p.C i.val) j := by
  let e := ((picks ids).orderIsoOfFin rfl).toEquiv
  rw [Residual.geometry,columns,sum_flat,List.map_ofFn,List.sum_ofFn]
  rw [← Equiv.sum_comp e (fun i => β (some (.inr i)) * represent (p.C i.val) j),f.column]
  exact sum_congr rfl fun i _ => window_coeff _ _ (e i).val _ j

def update (f : Encoding B p) (u : Residual B p) (s : p.State)
    (ids : p.Draws) (β : p.Coeff ids) :=
  u.add (β none) (ood s ids β) (f.columns ids β)

theorem update_finish (f : Encoding B p) (u : Residual B p) (s : p.State)
    (init : u.finish = s.w) (ids : p.Draws) (β : p.Coeff ids) :
    (f.update u s ids β).finish = (s.reduced ids β).w := by
  rw [update,Residual.add_finish,init]
  funext j
  rw [Pi.add_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,column_terms]
  simp only [Residual.tensors,ood,List.map_ofFn,List.sum_ofFn,Function.comp_apply,
    State.reduced,State.constraints,Eqn.batch,Terms,Fintype.sum_option,Fintype.sum_sum_type,
    claims,f.index,sample_coeff]
  rw [add_assoc]

end Encoding


end
end FormalProof4FHE.HasteBoots.HayateSwitch
