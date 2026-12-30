module
public import FormalProof4FHE.HasteBoots.HayateSwitchPowers

@[expose] public section
/-! Combine the explicit vector, sample tensors and geometric terms without materializing intermediate residuals. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch
open Finset Module HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open Plan

structure Residual (B : Type) {E : Type} [Field E] (p : Plan E) where
  explicit : p.Message
  scale : E
  terms : List (Tensor p.m E)
  powers : List (Power B E)

namespace Residual

variable {B E : Type} [Field B] [Field E] [Algebra B E] {p q : Plan E}


def start (B : Type) (w : p.Message) : Residual B p := ⟨w,1,[],[]⟩

def tensors (ts : List (Tensor p.m E)) : p.Message :=
  fun j => (ts.map (fun t => t.value j.val)).sum

def geometry (us : List (Power B E)) : p.Message :=
  fun j => (us.map (fun u => u.value j.val)).sum

def finish (s : Residual B p) : p.Message :=
  s.scale • s.explicit + tensors (p := p) s.terms + geometry (p := p) s.powers

theorem start_finish (w : p.Message) : (start B w).finish = w := by
  funext j
  simp [start,finish,tensors,geometry]

def add (s : Residual B p) (x : E) (ts : List (Tensor p.m E)) (us : List (Power B E)) :
    Residual B p :=
  ⟨s.explicit, x * s.scale, s.terms.map (Tensor.rescale x) ++ ts,
    s.powers.map (Power.rescale x) ++ us⟩

private theorem map_scale {U : Type} (x : E) (us : List U) (f : U → E) :
    (us.map fun u => x * f u).sum = x * (us.map f).sum := by
  induction us <;> simp_all [mul_add]

theorem add_finish (s : Residual B p) (x : E) (ts : List (Tensor p.m E))
    (us : List (Power B E)) :
    (s.add x ts us).finish =
      x • s.finish + tensors (p := p) ts + geometry (p := p) us := by
  funext j
  simp only [finish,add,tensors,geometry,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    List.map_append,List.sum_append,List.map_map,Function.comp_def,Tensor.value_rescale,
    Power.value_rescale,mul_add,map_scale x]
  ring

def foldMap (l : Layout p q) (γ : Fin q.d → E) : p.Message →ₗ[E] q.Message where
  toFun w := collapse γ (split l w)
  map_add' w v := by
    funext j
    simp [collapse_eq,split,combine,mul_add,sum_add_distrib]
  map_smul' x v := by
    funext j
    simp [collapse_eq,split,combine,mul_sum,mul_left_comm x]

def shrink (h : p.k = 2^q.d * q.k) (len : p.m = q.m+q.d)
    (s : Residual B p) (γ : Fin q.d → E) : Residual B q :=
  ⟨foldMap (rowMajor p q h) γ s.explicit,s.scale,
    s.terms.map (fun u => u.restrict len γ),
    s.powers.map (fun u => u.shrink q.k γ)⟩

theorem fold_tensors (h : p.k = 2^q.d * q.k) (cap : q.k = 2^q.m)
    (len : p.m = q.m+q.d) (ts : List (Tensor p.m E)) (γ : Fin q.d → E) :
    foldMap (rowMajor p q h) γ (tensors (p := p) ts) =
      tensors (p := q) (ts.map (fun u => u.restrict len γ)) := by
  induction ts with
  | nil =>
    rw [show tensors (p := p) [] = 0 by ext; simp [tensors],map_zero]
    ext; simp [tensors]
  | cons u ts ih =>
    have cons {r : Plan E} (a : Tensor r.m E) (b : List (Tensor r.m E)) :
        tensors (p := r) (a::b) = (fun j => a.value j.val) + tensors (p := r) b := by
      funext j; simp [tensors]
    rw [cons,map_add,ih,List.map_cons,cons]
    exact congrArg (· + _) (funext (Tensor.fold_plan h cap len u γ))

theorem fold_powers (h : p.k = 2^q.d * q.k) (us : List (Power B E)) (γ : Fin q.d → E) :
    foldMap (rowMajor p q h) γ (geometry (p := p) us) =
      geometry (p := q) (us.map (fun u => u.shrink q.k γ)) := by
  induction us with
  | nil =>
    rw [show geometry (p := p) ([] : List (Power B E)) = 0 by ext; simp [geometry],map_zero]
    ext; simp [geometry]
  | cons u us ih =>
    have cons (r : Plan E) (a : Power B E) (b : List (Power B E)) :
        geometry (p := r) (a::b) = (fun j => a.value j.val) + geometry (p := r) b := by
      funext j; simp [geometry]
    rw [cons,map_add,ih,List.map_cons,cons]
    exact congrArg (· + _) (funext (Power.fold_plan h u γ))

theorem shrink_finish (h : p.k = 2^q.d * q.k) (cap : q.k = 2^q.m)
    (len : p.m = q.m+q.d) (s : Residual B p) (γ : Fin q.d → E) :
    (s.shrink h len γ).finish = collapse γ (split (rowMajor p q h) s.finish) := by
  change _ = foldMap (rowMajor p q h) γ s.finish
  rw [finish,finish,map_add,map_add,map_smul,fold_tensors h cap len,fold_powers]
  rfl

end Residual


end
end FormalProof4FHE.HasteBoots.HayateSwitch
