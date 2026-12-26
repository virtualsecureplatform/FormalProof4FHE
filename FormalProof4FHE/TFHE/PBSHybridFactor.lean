module
public import FormalProof4FHE.TFHE.PBSHybridBinary
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Hybrid
open Triple.Dormant
open Merge (Frame)
open Response (attach)
open Shared.Circuit (push)
variable (t : Twiddles) (d : ℕ) (k : Response.Fixed)
variable (v : Bits) (f : Registers)

def computed (os : List Op) (o : Op) := o.1 < os.length ∧ o.2 < os.length
instance (os : List Op) (o : Op) : Decidable (computed os o) := by unfold computed;infer_instance

def multiplier (os : List Op) (o : Op) :=
  if o.1 = o.2 then factor else if computed os o then factor^2 else factor

theorem multiplier_pos (os : List Op) (o : Op) : 0 ≤ multiplier os o := by
  unfold multiplier factor
  split_ifs <;> norm_num

def second (o : Op) (z y : Frame) := if o.1 = o.2 then z else y

theorem reference (os : List Op) (o : Op) (p : Cipher → Cipher → ℝ) (hp : ∀ a b, 0 ≤ p a b) :
    weight t d k v f os (fun g => p (g o.1) (g o.2)) ≤
      multiplier os o * 𝔼 z, 𝔼 y,
        p (represent t k f os o.1 z) (represent t k f os o.2 (second o z y)) := by
  rw [multiplier]
  split
  next h =>
    simp only [second,h,ite_true,Fintype.expect_const]
    exact unary t d k v f os (fun a => p a a) (fun a => hp a a) o.2
  split
  · exact binary t d k v f p hp os _ _
  next h =>
    by_cases hl : o.1 < os.length
    · have hr : ¬o.2 < os.length := fun hh => h ⟨hl,hh⟩
      have he (z : Frame) : represent t k f os o.2 z = f (o.2-os.length) := by
        simp [represent,hr]
      simp only [he,Fintype.expect_const]
      refine (support t d k v f os ?_).trans
        (unary t d k v f os (fun a => p a (f (o.2-os.length))) (fun a => hp _ _) o.1)
      intro g hg
      rw [hg.2 _ (Nat.le_of_not_gt hr)]
    have he (z : Frame) : represent t k f os o.1 z = f (o.1-os.length) := by
      simp [represent,hl]
    by_cases h₀ : o.1 = o.2
    · rw [←h₀]
      simp only [he,Fintype.expect_const]
      refine (support t d k v f os ?_).trans (le_trans
        (constant t d k v f os _ (hp (f (o.1-os.length)) (f (o.1-os.length))))
        (le_mul_of_one_le_left (hp _ _) (by norm_num [factor])))
      intro g hg
      rw [hg.2 _ (Nat.le_of_not_gt hl)]
    simp only [he,second,h₀,ite_false,Fintype.expect_const]
    refine (support t d k v f os ?_).trans
      (unary t d k v f os (p (f (o.1-os.length))) (hp _) o.2)
    intro g hg
    rw [hg.2 _ (Nat.le_of_not_gt hl)]
end Circuit.Hybrid
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
