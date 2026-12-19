module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionPbsSender

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionAuxSplit

open WhirGoldFour (K)
open WhirOtp (Memory Terms eval block pad scaled joined eval_scaled eval_block eval_joined)
open WhirStageWeights (eval_append)
open WhirGateLayout (Circuit)
open WhirLookupRegistration (Setup)
open WhirGkrCircuit (Plan spec full design allRows)
open WhirAuxBuilder (Linear Patch)
open WhirMultiplicity (circuit Lookup)
noncomputable section

variable {n m k : ℕ} {s br ks : Setup} (a : Memory) (z : K)

def term (i : Fin n) (ts : Terms) := z^(i.val+1) * eval a ts
def total (c : Circuit n m k) := ∑ i, term a z i (c.equations i).aux
def portion {I J : Type} [Fintype J] (p : Patch I J n m) :=
  ∑ i, term a z (p.pos i) (p.eqn i).row.aux

/-- Separate an injective family of writes at indices that were empty.
No need to scan or materialize the untouched positions. -/
theorem splice {I : Type} [Fintype I] (pos : I → Fin n) (inj : Function.Injective pos)
    (f g : Fin n → K) (w : I → K)
    (value : ∀ i, f (pos i) = w i) (blank : ∀ i, g (pos i) = 0)
    (off : ∀ j, j ∉ Set.range pos → f j = g j) :
    ∑ j, f j = ∑ i, w i + ∑ j, g j := by
  have h : ∑ i, w i = ∑ j, (f j - g j) := by
    refine Fintype.sum_of_injective pos inj _ _ ?_ ?_
    · intro j outside
      rw [off j outside,sub_self]
    · intro i
      rw [value,blank,sub_zero]
  rw [h,Finset.sum_sub_distrib,sub_add_cancel]

theorem two (i j : Fin n) (ne : i ≠ j) (f g : Fin n → K)
    (hi : g i = 0) (hj : g j = 0)
    (off : ∀ t, t ≠ i → t ≠ j → f t = g t) :
    ∑ t, f t = (f i + f j) + ∑ t, g t := by
  let loc := fun b : Bool => if b then j else i
  have inj : Function.Injective loc := by
    rintro (_|_) (_|_) h <;> simp [loc,ne,ne.symm] at h ⊢
  have eq := splice loc inj f g (fun b => f (loc b)) (fun _ => rfl)
    (by intro b; cases b; exact hi; exact hj)
    (fun t out => off t (fun e => out ⟨false,e.symm⟩) (fun e => out ⟨true,e.symm⟩))
  rw [eq,Fintype.sum_bool,add_comm (f (loc true))]
  rfl

theorem pair {I J L M : Type} [Fintype J] [Fintype M]
    (p : Patch I J n m) (q : Patch L M n m) :
    portion a z (WhirGkrCircuit.merge p q) = portion a z p + portion a z q :=
  Fintype.sum_sum_type _

theorem blankTerm (i : Fin n) : term a z i [] = 0 := mul_zero _

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionAuxSplit
