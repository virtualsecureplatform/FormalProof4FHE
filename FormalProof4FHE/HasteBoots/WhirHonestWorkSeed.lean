module
public import FormalProof4FHE.HasteBoots.WhirHonestWorkSurvival

@[expose] public section
/-! Combine seed predictions and collisions at each first observation. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestWorkSeed
open InputIndexedOracle NativeTranscript MeasureTheory Finset
open WhirMerkleCache (past hit stable prior prior_mem prior_card prefix_seen cache_eq)
open WhirSeedPrefix (bad guess clash earlier predictions expand)
open WhirHonestWorkSurvival (Known charge)
open WhirSharedMachine (history seen first)
noncomputable section

variable {S A : Type} (step : S → OracleMachine.Command S A) (s : S)

def targets (i : ℕ) (w : World) :=
  expand 32 (predictions step s i w) ∪ expand 32 (earlier step s 32 i w)

theorem fixed {i q : ℕ} (le : i ≤ q) (u v : World)
    (eq : (past step s q v).run = (past step s q u).run) :
    targets step s i v = targets step s i u := by
  have same : prior step s i v = prior step s i u := by
    ext d
    rw [prior_mem,prior_mem,(stable step s le u v eq).2]
  have p : predictions step s i v = predictions step s i u := by
    apply image_congr
    intro j hj
    dsimp only
    rw [(stable step s ((Nat.le_of_lt_succ (mem_range.mp hj)).trans le) u v eq).1]
  rw [targets,targets,p,earlier,earlier,same]

theorem cap (i : ℕ) (w : World) : (targets step s i w).card ≤ (2*i+1) * 256^32 := by
  have a : (predictions step s i w).card ≤ i+1 := card_image_le.trans (card_range _).le
  have b : (earlier step s 32 i w).card ≤ i := card_image_le.trans (prior_card step s i w)
  refine (card_union_le _ _).trans ((Nat.add_le_add (WhirSeedPrefix.size 32 _)
    (WhirSeedPrefix.size 32 _)).trans ?_)
  rw [← Nat.add_mul]
  exact Nat.mul_le_mul_right _ (by omega)

def failure (q : ℕ) := ⋃ i : Fin q, hit step s i (targets step s i)

theorem cover (q : ℕ) : bad step s q 32 ⊆ failure step s q := by
  rintro w (a|a)
  · obtain ⟨i,x,h,f,m⟩ := Set.mem_iUnion.mp a
    exact Set.mem_iUnion.mpr ⟨i,x,h,f,mem_union.mpr (.inl m)⟩
  · obtain ⟨i,x,h,f,m⟩ := Set.mem_iUnion.mp a
    exact Set.mem_iUnion.mpr ⟨i,x,h,f,mem_union.mpr (.inr m)⟩

private theorem preserve (q : ℕ) (u v : World)
    (eq : (past step s q v).run = (past step s q u).run)
    (badRun : u ∈ failure step s q) : v ∈ failure step s q := by
  obtain ⟨i,x,h,f,m⟩ := Set.mem_iUnion.mp badRun
  have same := (stable step s i.isLt.le u v eq).1
  have obs := WhirLiftFreeze.observed step s q u i x f
  have hx := (cache_eq step s q u x _).mpr ⟨obs,rfl⟩
  rw [← (stable step s le_rfl u v eq).2] at hx
  refine Set.mem_iUnion.mpr ⟨i,x,?_,?_,?_⟩
  · unfold seen; rw [same]; exact h
  · rw [same]; exact f
  · rw [fixed step s i.isLt.le u v eq,((cache_eq step s q v x _).mp hx).2]
    exact m

theorem known (q : ℕ) : Known step s q (failure step s q)ᶜ :=
  fun u v eq => not_congr ⟨preserve step s q v u eq.symm,preserve step s q u v eq⟩

set_option exponentiation.threshold 512 in
theorem next (q : ℕ) :
    law (failure step s (q+1)) ≤ law (failure step s q) +
      law (failure step s q)ᶜ * (((2*q+1 : ℕ) : ENNReal) / 2^256) := by
  have sub : failure step s (q+1) ⊆ failure step s q ∪
      ((failure step s q)ᶜ ∩ hit step s q (targets step s q)) := by
    intro w badRun
    by_cases done : w ∈ failure step s q
    · exact .inl done
    obtain ⟨i,h⟩ := Set.mem_iUnion.mp badRun
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ i.isLt) with lt|eq
    · exact .inl (Set.mem_iUnion.mpr ⟨⟨i,lt⟩,h⟩)
    · exact .inr ⟨done,by rw [← eq]; exact h⟩
  refine (measure_mono sub).trans ((measure_union_le _ _).trans (add_le_add le_rfl ?_))
  refine (charge step s q _ _ (known step s q) _ (cap step s q) (fixed step s le_rfl)).trans ?_
  apply mul_le_mul_of_nonneg_left _ bot_le
  apply le_of_eq
  rw [Nat.cast_mul,Nat.cast_pow,ENNReal.div_eq_div_iff (by positivity) (by finiteness)
    (by positivity) (by finiteness)]
  ring

end
end FormalProof4FHE.HasteBoots.WhirHonestWorkSeed
