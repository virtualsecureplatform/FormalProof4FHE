module
public import FormalProof4FHE.HasteBoots.HayateDesignNonzero
public import Mathlib.Data.Finset.Sort

@[expose] public section
/-! Remove the universal power of X. The remaining degree is at most r(k-r). -/
namespace FormalProof4FHE.HasteBoots.HayateDesign
open Finset Module Polynomial
open scoped Classical
noncomputable section

variable {F : Type} [Field F] {K N r : ℕ}


def baseDegree (r : ℕ) := ∑ i : Fin r, i.val

theorem increasing_lower (p : Fin r → Fin K) (h : StrictMono p) (i : Fin r) :
    i.val ≤ (p i).val := by
  obtain ⟨n,hn⟩ := i
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have step : (p ⟨n,by omega⟩).val < (p ⟨n+1,hn⟩).val :=
      h (show (⟨n,by omega⟩ : Fin r) < ⟨n+1,hn⟩ from Nat.lt_succ_self _)
    exact Nat.succ_le_of_lt ((ih (by omega)).trans_lt step)

theorem weight_bounds {p : Fin r → Fin K} (inj : Function.Injective p) :
    baseDegree r ≤ weight p ∧ weight p ≤ baseDegree r + r*(K-r) := by
  let s := univ.image p
  have hs : s.card = r := by rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin]
  let f := s.orderEmbOfFin hs
  have hsum : weight p = weight f := by
    have u : univ.image f = univ.image p := image_orderEmbOfFin_univ _ _
    unfold weight
    rw [← sum_image (f := Fin.val) inj.injOn,← sum_image (f := Fin.val) f.injective.injOn,u]
  rw [hsum]
  constructor
  · exact sum_le_sum fun i _ => increasing_lower f f.strictMono i
  have up (i : Fin r) : (f i).val ≤ i.val + (K-r) := by
    have mono : StrictMono (fun j : Fin r => (f j.rev).rev) := by
      intro x y lt
      exact Fin.rev_lt_rev.mpr (f.strictMono (Fin.rev_lt_rev.mpr lt))
    have hi := increasing_lower _ mono i.rev
    simp only [Fin.rev_rev,Fin.val_rev] at hi
    omega
  refine (sum_le_sum (s := univ) (fun i _ => up i)).trans ?_
  simp [sum_add_distrib,baseDegree]

def reduced (g : F) (v : Fin r → Fin K → F) :=
  ∑ p : Fin r → Fin K, C ((∏ j, (g^(p j).val)^j.val) * minor v p) *
    X^(weight p - baseDegree r)

theorem remove_power (g : F) (v : Fin r → Fin K → F) :
    wronskian g v = reduced g v * X^baseDegree r := by
  rw [by_minors,reduced,sum_mul]
  refine sum_congr rfl fun p _ => ?_
  by_cases h : minor v p = 0
  · simp [h]
  rw [mul_assoc,← pow_add,Nat.sub_add_cancel (weight_bounds (minor_injective h)).1]

theorem reduced_degree (g : F) (v : Fin r → Fin K → F) :
    (reduced g v).natDegree ≤ r*(K-r) := by
  apply natDegree_sum_le_of_forall_le
  intro p _
  by_cases h : minor v p = 0
  · simp [h]
  have b := (weight_bounds (minor_injective h)).2
  refine (natDegree_C_mul_le ..).trans ?_
  rw [natDegree_X_pow]
  omega

end
end FormalProof4FHE.HasteBoots.HayateDesign
