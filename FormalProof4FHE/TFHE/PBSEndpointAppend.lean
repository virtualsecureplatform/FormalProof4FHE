module
public import FormalProof4FHE.TFHE.PBSEndpointTest
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Endpoint
open Triple.Dormant Hybrid Transcript
open Logged (Cells played sample)
variable (t : Twiddles) (d : ℕ) (k : Response.Fixed)
variable (v : Bits) (f : Registers) (o : Op) (bs : List Op)
local notation "S" => Logged.setup k
local notation "E" => Logged.errors k

open Logged (unfoldWith)

/-- Extending a deterministic run by one gate splits failure exactly.
Equality of the two reply rules is required only at earlier indices. -/
theorem append (r : Fin bs.length → Cipher → Vector)
    (q : Fin (bs ++ [o]).length → Cipher → Vector)
    (h : ∀ i j, i.val = j.val → r i = q j) :
    flag (¬ clean t d k v f (bs ++ [o]) (unfoldWith t k f (bs ++ [o]) q)) =
    flag (¬ clean t d k v f bs (unfoldWith t k f bs r)) +
    flag (first t d k v f (bs ++ [o]) (unfoldWith t k f (bs ++ [o]) q)) := by
  induction bs generalizing v f with
  | nil => simp only [List.nil_append,clean,first,↓reduceIte,not_true_eq_false,
      flag_false (by simp : ¬False),zero_add,and_true]
  | cons a bs ih =>
    change Fin (a :: (bs ++ [o])).length → Cipher → Vector at q
    change flag (¬ clean t d k v f (a :: (bs ++ [o])) (unfoldWith t k f (a :: (bs ++ [o])) q)) =
      flag (¬ clean t d k v f (a :: bs) (unfoldWith t k f (a :: bs) r)) +
      flag (first t d k v f (a :: (bs ++ [o])) (unfoldWith t k f (a :: (bs ++ [o])) q))
    rw [Logged.sequence t k f a (bs ++ [o]),Logged.sequence t k f a bs,
      clean,clean,first]
    have h₀ := h 0 (0 : Fin (a :: (bs ++ [o])).length) rfl
    simp only [Fin.cons_zero,Fin.tail_cons,(by simp : bs ++ [o] ≠ []),
      ↓reduceIte,h₀]
    by_cases ha : rightNow t d k v f a
      (ColumnLaw.observe S E (Hybrid.query f a) (q 0 (Hybrid.query f a)))
    · simp only [ha,true_and]
      exact ih _ _ (Fin.tail r) (Fin.tail q) fun i j hij =>
        h i.succ j.succ (congrArg Nat.succ hij)
    simp [ha]

theorem dropMean {n m : ℕ} (h : m = n + 1)
    (g : (Fin n → Vector) → ℝ) (f : (Fin m → Vector) → ℝ)
    (j : (Fin m → Vector) → ℝ)
    (hf : ∀ u z, (∀ i k, i.val = k.val → u i = z k) → f z = g u + j z) :
    (𝔼 z, f z) = (𝔼 u, g u) + (𝔼 z, j z) := by
  subst m
  let e := Fin.snocEquiv (fun _ : Fin (n+1) => Vector)
  have he : ∀ z, f z = g (Fin.init z) + j z := by
    intro z
    exact hf _ _ fun i k hik => congrArg z (Fin.ext hik : i.castSucc = k)
  simp only [he,Finset.expect_add_distrib]
  congr 1
  rw [← Fintype.expect_equiv e (fun y => g y.2) (fun z => g (Fin.init z))
    (fun y => congrArg (fun w => g w.2) (e.symm_apply_apply y).symm),
    ←Finset.univ_product_univ,Finset.expect_product]
  simp only [Fintype.expect_const]
end Circuit.Endpoint
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
