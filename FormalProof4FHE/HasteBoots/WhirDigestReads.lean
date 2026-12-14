module
public import FormalProof4FHE.HasteBoots.WhirInitialReplay

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirDigestReads
open InputIndexedOracle NativeTranscript
open WhirMultiProof
open WhirCacheAgreement (All Extends Protected)
open WhirMerkleCache (protectedSet)
open WhirBatchBridge (base project)
open WhirSharedPath (Instance sourceWord)
open WhirAuxMask (frozenMask)
open NativeRootMessage (Digest)
open scoped Classical
noncomputable section

def Same (c f : Cache) (d : Digest) := ∀ x, c x = some d ↔ f x = some d
def On (c f : Cache) (ds : Finset Digest) := ∀ d ∈ ds, Same c f d

variable {c f : Cache} {d : Digest} {h : ℕ}

theorem resolve_eq {P : Type} (enc : P → Input) (none : P) (same : Same c f d) :
    resolve c enc none d = resolve f enc none d := by
  let pick := fun (p : P → Prop) => if h : ∃ x, p x then h.choose else none
  exact congrArg pick (show (fun x => c (enc x) = some d) = (fun x => f (enc x) = some d)
    from funext fun x => propext (same (enc x)))

theorem path (agree : On c f (targets c d h)) (j i : ℕ) (le : j ≤ h) (lt : i < 2^j) :
    frozen c d h j i = frozen f d h j i := by
  induction j generalizing i with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ] at lt
    have sub : i/2 < 2^j := by omega
    rw [frozen,frozen,resolve_eq _ _ (agree _ (target_mem (by omega : j ≤ h) sub)),
      ih _ (by omega) sub]

theorem word_eq {P : Type} (enc : ℕ → P → Input) (none : P)
    (agree : On c f (targets c d h)) (i : Fin (2^h)) :
    word enc none c d h i.val = word enc none f d h i.val := by
  rw [word,word,resolve_eq _ _ (agree _ (target_mem (le_refl h) i.isLt)),
    path agree h i.val le_rfl i.isLt]

theorem cell (ctx : Digest) (info : Descriptor)
    (agree : On c f (targets c info.tree 15)) (i : Fin (2^15)) (j : Fin 4) :
    WhirBatchBridge.cell ctx (project c info) i j =
      WhirBatchBridge.cell ctx (project f info) i j := by
  unfold project
  split <;> simp only [WhirBatchBridge.cell,GroupProof.data,word_eq _ _ agree i]

def needed (inst : Instance) (old : Cache) :=
  targets old inst.maskRoot 15 ∪ Finset.univ.biUnion fun i =>
    protectedSet inst.commitments.ctx (inst.commitments.roots i) 15 old

theorem size (inst : Instance) (old : Cache) : (needed inst old).card ≤ 5*2^16-1 := by
  have bound := target_bound old inst.maskRoot 15
  have other := Finset.card_biUnion_le (s := Finset.univ)
    (t := fun i => protectedSet inst.commitments.ctx (inst.commitments.roots i) 15 old)
  have lim := other.trans (Finset.sum_le_sum fun i _ =>
    WhirMerkleCache.protected_card inst.commitments.ctx (inst.commitments.roots i) 15 old)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at lim
  exact (Finset.card_union_le _ _).trans ((Nat.add_le_add bound lim).trans (by decide))

theorem mixed_eq (inst : Instance) (eta : WhirGoldFour.K)
    (agree : On c f (needed inst c)) : sourceWord inst c eta = sourceWord inst f eta := by
  have mask : On c f (targets c inst.maskRoot 15) :=
    fun _ hd => agree _ (Finset.mem_union_left _ hd)
  funext i j
  have same (u : Fin 4) :
      WhirBatchBridge.cell inst.commitments.ctx (base inst.commitments c u) i j =
      WhirBatchBridge.cell inst.commitments.ctx (base inst.commitments f u) i j := by
    have hit : On c f (protectedSet inst.commitments.ctx (inst.commitments.roots u) 15 c) :=
      fun _ hd => agree _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨u,Finset.mem_univ _,hd⟩))
    have info : metadata inst.commitments.ctx c (inst.commitments.roots u) =
        metadata inst.commitments.ctx f (inst.commitments.roots u) :=
      resolve_eq _ _ (hit _ (Finset.mem_insert_self ..))
    rw [base,base,← info]
    exact cell _ _ (fun _ hd => hit _ (Finset.mem_insert_of_mem hd)) i j
  unfold sourceWord mixed rows
  unfold WhirBatchBridge.cell at same
  rw [funext same]
  simp only [frozenMask,GroupProof.data,word_eq _ _ mask i]

theorem stable {inst : Instance} (held : All inst.commitments c f)
    (mask : Safe c f inst.maskRoot 15) : On c f (needed inst c) := by
  intro d hd x
  refine ⟨held.1 x d,fun hf => Classical.byContradiction fun no => ?_⟩
  rcases Finset.mem_union.mp hd with h|h
  · exact mask.stable ⟨x,d,h,hf,no⟩
  obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp h
  exact (held.2 i).2 ⟨x,d,hi,hf,no⟩

end
end FormalProof4FHE.HasteBoots.WhirDigestReads
