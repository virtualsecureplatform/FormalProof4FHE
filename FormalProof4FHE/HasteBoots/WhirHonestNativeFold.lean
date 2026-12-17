module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeBounds

@[expose] public section
/-! Fold independently encoded physical rows and the masking polynomial using the sampled coefficients. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeFold
open WhirGoldFour (K)
open WhirSharedSumcheck (dot)
open WhirCosetEvaluation (value)
open WhirAuxLinear (poly)
open WhirHonestCompleteRows (evaluate encode)
open WhirMainInner (Batch)
open WhirJointBatch (main)
open WhirLiftBatch (Row unblind unblind_fold)
open WhirAgreement (mix)
open Finset
noncomputable section

variable {r : ℕ} (t : Fin r → K) (a : ℕ → K) (b : Fin r → ℕ → K)

def fold (i : ℕ) := a i + ∑ j, t j * b j i

theorem linear (n : ℕ) (v : ℕ → K) :
    dot n (fold t a b) v = dot n a v + ∑ j, t j * dot n (b j) v := by
  simp only [dot,fold,add_mul,sum_add_distrib,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm (s := range n) (t := univ)]

variable (u : K → K) (v : Fin r → K → K)

def symbol (p : ℕ → K) (f : K → K) (z : K) :=
  value 18 p z + z^(2^18) * f z

def blind (z : K) := u z + ∑ j, t j * v j z

theorem eval (z : K) :
    symbol (fold t a b) (blind t u v) z =
      symbol a u z + ∑ j, t j * symbol (b j) (v j) z := by
  simp only [symbol,value,linear,blind,mul_add,mul_sum,sum_add_distrib]
  have eq : ∑ j, z^(2^18) * (t j * v j z) = ∑ j, t j * (z^(2^18) * v j z) :=
    sum_congr rfl (fun _ _ => mul_left_comm ..)
  rw [eq]
  abel

def row (d : Batch) (p : ℕ → K) (f : K → K) : Row (2^20) :=
  ⟨fun i => symbol p f (main.xs i),dot (2^18) p d.weights,
    fun i => symbol p f (d.alpha i)⟩

variable (d : Batch)

theorem combined (tail : ∀ z, (poly d.tail).eval z = blind t u v z) :
    row d a u + mix (fun j => row d (b j) (v j)) t = encode (fold t a b) d := by
  apply Prod.ext
  · funext i
    simp only [mix,LinearMap.coe_mk,AddHom.coe_mk,Prod.fst_add,Prod.fst_sum,
      Prod.smul_fst,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,row,encode,evaluate,tail]
    exact (eval t a b u v _).symm
  apply Prod.ext
  · simp only [mix,LinearMap.coe_mk,AddHom.coe_mk,Prod.snd_add,Prod.snd_sum,Prod.smul_snd,
      Prod.fst_add,Prod.fst_sum,Prod.smul_fst,smul_eq_mul,row,encode,linear]
  · funext i
    simp only [mix,LinearMap.coe_mk,AddHom.coe_mk,Prod.snd_add,Prod.snd_sum,Prod.smul_snd,
      Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,row,encode,evaluate,tail]
    exact (eval t a b u v _).symm

theorem opened (init : Row (2^20)) (data : Fin r → Row (2^20)) (otp : K) (pads : Fin r → K)
    (first : unblind init otp = row d a u)
    (rest : ∀ j, unblind (data j) (pads j) = row d (b j) (v j))
    (tail : ∀ z, (poly d.tail).eval z = blind t u v z) :
    unblind (init + mix data t) (otp + ∑ i, t i * pads i) = encode (fold t a b) d := by
  rw [← unblind_fold,first,funext rest,combined t a b u v d tail]

end
end FormalProof4FHE.HasteBoots.WhirHonestNativeFold
