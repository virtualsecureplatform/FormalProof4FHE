module
public import FormalProof4FHE.HasteBoots.WhirHonestWorkLimit
public import FormalProof4FHE.HasteBoots.WhirHonestWorkPrior

@[expose] public section
/-! Successful verification needs an early successful proof-of-work block. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestWorkFirst
open WhirHonestAdaptivePlan (value result)
open WhirHonestWorkPrior (win)
open WhirJointQueries (Nonce powInput seedPhase)
open InputIndexedOracle NativeTranscript
open WhirGoldFour (K)
open NativeRootMessage (Digest)
open WhirSharedMachine (shared)
open WhirHonestCompleteRound (draws)
open WhirHonestWorkOpen (series auth)
open WhirMainWire (Wire first verify)
open WhirLiftCache (Groups)
open WhirStageReader (Spec Message)
open WhirMainInner (Readers)
open NativeBabyBearLookupLogBudget (Entries)
open WhirForkExecution (Check next)
open WhirHonestWorkVerifier (log append separated)
open WhirHonestWorkFocus (relevant)
open WhirHonestQueryRank (inputs)
open WhirHonestNonceScope (Separated blank seq)
open scoped Classical
noncomputable section

variable {A B : Type} (w : World) (t : ℕ)


def Early (xs : List Observation) (n : ℕ) :=
  ∃ a b, xs = a ++ b ∧ (inputs (relevant t) a).card ≤ n ∧ win t a w

def Reaches (p : Check A) := ∀ a, value p w = some a → Early w t (log p w) 5

theorem extendLog (l m : List Observation) {n : ℕ} (h : Early w t l n) :
    Early w t (l ++ m) n := by
  obtain ⟨a,b,rfl,le,ok⟩ := h
  exact ⟨a,b ++ m,List.append_assoc ..,le,ok⟩

theorem prepend (l m : List Observation) {n k : ℕ}
    (le : (inputs (relevant t) l).card ≤ k) (h : Early w t m n) :
    Early w t (l ++ m) (k+n) := by
  obtain ⟨a,b,rfl,ha,x,hx,ok⟩ := h
  refine ⟨l ++ a,b,(List.append_assoc ..).symm,
    (WhirHonestWorkVerifier.add ..).trans (Nat.add_le_add le ha),x,?_,ok⟩
  simp only [inputs,WhirMerkleCache.keys,List.filterMap_append,List.toFinset_append,
    Finset.filter_union] at hx ⊢
  exact Finset.mem_union_right _ hx

theorem reject : Reaches w t (.pure none : Check A) := by
  intro a h
  cases h

theorem head {p : Check A} {f : A → Check B} (h : Reaches w t p) :
    Reaches w t (next p f) := by
  intro b ok
  unfold next at ok ⊢
  rw [append]
  apply extendLog
  rw [result] at ok
  cases he : value p w with
  | none => rw [he] at ok; cases ok
  | some a => exact h a he

theorem skip {p : Check A} {f : A → Check B} (sep : Separated p)
    (rest : ∀ a, value p w = some a → Reaches w t (f a)) :
    Reaches w t (next p f) := by
  intro b ok
  unfold next at ok ⊢
  rw [result] at ok
  rw [append]
  have le : (inputs (relevant t) (log p w)).card ≤ 0 := by
    rw [separated _ _ _ sep,Finset.card_empty]
  rw [← Nat.zero_add 5]
  apply prepend w t _ _ le
  cases he : value p w with
  | none => rw [he] at ok; cases ok
  | some a => rw [he] at ok; exact rest a he b ok

theorem draw (tr : Transcript) (nonce : Nonce) (g bits num : ℕ) (hg : g = 17 ∨ g = 18) :
    Reaches w t (WhirProofRounds.draw tr nonce g bits num) := by
  intro a ha
  have ok : WhirForkExecution.Passed w (log (WhirProofRounds.draw tr nonce g bits num) w)
      (WhirProofRounds.draw tr nonce g bits num) a := ⟨ha,List.Sublist.refl _⟩
  obtain ⟨seed,len,pass,_⟩ := WhirProofRounds.drawn ok
  obtain ⟨s,hs,rest⟩ := WhirForkExecution.split ok
  obtain ⟨d,hd,_⟩ := WhirForkExecution.split rest
  have eq : (seedPhase tr w).run.1 = s := WhirProofRounds.result hs
  subst s
  refine ⟨_,[],(List.append_nil _).symm,WhirHonestWorkMain.length w t (draws _ _ _ _ _ _),
    powInput a.seed nonce,Finset.mem_filter.mpr ⟨?_,WhirHonestWorkFocus.pow len t nonce⟩,
    pass.1,pass.2.1,pass.2.2.trans_le ?_⟩
  · rw [seed]
    let x := powInput (seedPhase tr w).run.1 nonce
    apply List.mem_toFinset.mpr
    refine List.mem_filterMap.mpr ⟨.hash x (List.ofFn (block w x 0 64)),hd.2.subset ?_,?_⟩
    · exact List.mem_singleton_self _
    · change (if 0 < (List.ofFn (block w x 0 64)).length then some x else none) = some x
      simp
  · rcases hg with rfl|rfl <;> decide

variable {S R : Type} {q g m p r : ℕ} (ctx pr : Digest) (fuel : ℕ)
    (G : Groups m r) (grind : g = 17 ∨ g = 18) (base : Readers S R q)
    (spec : Spec p r) (msg : Message spec) (data : Wire G)

theorem total : Reaches w t (verify ctx fuel pr grind base spec msg G data) := by
  unfold verify
  apply head
  unfold first WhirForkExecution.guard
  split
  · apply head
    unfold WhirMainSegment.program
    apply skip w t (series _ _ _ _ _ _ _ _)
    intro _ _
    apply head
    unfold WhirProofRounds.exchange
    apply skip w t (WhirHonestNonceScope.draw _ _ _ _)
    intro _ _
    exact head w t (draw _ _ _ _ _ _ _ grind)
  · exact reject w t

end
end FormalProof4FHE.HasteBoots.WhirHonestWorkFirst
