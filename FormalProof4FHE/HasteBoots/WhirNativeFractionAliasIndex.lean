module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionMultiSlots

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionAliasIndex

open WhirGoldFour (K)
open WhirOtp (Memory Terms eval block pad scaled joined eval_scaled eval_block eval_joined)
open WhirStageWeights (Fits usable fits_append eval_append)
open WhirNativeFractionPbsVector (coeff const_eq cell_eq add_eq scale_eq total_eq)
open WhirNativeFractionAuxSplit (term)
open WhirUsedSources (Bank Id arity count address source rep row)
open WhirPulled (Query base)
open scoped Classical
noncomputable section

variable {m n h : ℕ} (b : Bank 0) (a : Memory) (z : K) (start : ℕ)

def prior (k : ℕ) := ∑ i : Id b, if i.val < k then arity b i else 0

theorem priorAt (i : Id b) (j : Fin (arity b i)) :
    (address b ⟨i,j⟩).val = prior b i.val + j.val := by
  rw [address,finSigmaFinEquiv_apply,prior,← Finset.sum_filter]
  refine congrArg (· + j.val) ?_
  refine Finset.sum_bij (fun (k : Fin i.val) _ => Fin.castLE i.isLt.le k)
    (fun k _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _,k.isLt⟩)
    (fun _ _ _ _ eq => Fin.ext (congrArg (@Fin.val b.size) eq)) ?_ (fun _ _ => rfl)
  intro k hk
  exact ⟨⟨k.val,(Finset.mem_filter.mp hk).2⟩,Finset.mem_univ _,rfl⟩

def lane (u v : ℕ) (z : K) (k : ℕ) (j : Fin 4) : Terms :=
  [(u+j.val,-(z^(k+j.val))),(v+j.val,z^(k+j.val))]

def sourceOff (x : Id b) := b.off + 4*x.val

def equalities (x : Id b) :=
  if rep b x = x then []
  else joined (lane (sourceOff b x) (sourceOff b (rep b x)) z (start + prior b x.val))

theorem laneFits (x : Id b) : sourceOff b x + 4 ≤ usable := by
  have h : b.off + b.size*4 ≤ usable := b.fit
  unfold sourceOff
  omega

theorem equalitiesFit (x : Id b) : Fits usable (equalities b z start x) := by
  unfold equalities
  split
  · exact WhirAuxBuilder.zeroTerms _
  apply WhirStageWeights.fits_joined
  intro j t ht
  have u := laneFits b x
  have v := laneFits b (rep b x)
  simp only [lane,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl <;> dsimp only <;> omega

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionAliasIndex
