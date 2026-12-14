module
public import FormalProof4FHE.HasteBoots.WhirMainReconstruct

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirMainHits
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirGoldFour (K)
open WhirSharedMachine (history)
open WhirForkExecution (Check Passed next split)
open WhirProofProgram (ensure ensured)
open WhirJointQueries (Nonce seedPhase positions Log)
open WhirMultiProof (Quartic extValue extWord Cache Safe array ext_final ext_binding)
open WhirCosetEvaluation (inverses domain powEval)
open WhirCosetFold (fold)
open WhirProofRounds (Opening Queries draw drawn values authenticate auth)
open WhirSharedSumcheck (State)
open WhirOodBinding (Node Ticket Config BlockTrace Ends put)
open WhirFoldTransfer (Attempt covered Draws vertices)
open WhirGateWire (scalar)
open WhirMerkleCache (cache)
open WhirVeilFirst (Trace nextNode connects expected)
open WhirPriorScalars (View)
noncomputable section

variable {S R : Type} {g q b k d n : ℕ} (step : S → OracleMachine.Command S R)
    (start : S) (u : World)

open WhirMainOpenings (attempt Final finish commit compared accumulated target answer)
open WhirMultiProof (Collision frozen word)
open WhirDigestReads (Same)

variable (ctx : Digest) (round : ℕ) (sample final : Cache) (root : Digest)

/-- The root and one digest at each level on a single path. -/
def spine (depth : ℕ) : ℕ → ℕ → Finset Digest
  | 0, _ => {root}
  | h+1, i => insert (frozen final root depth (h+1) i) (spine depth h (i/2))

def needed (depth : ℕ) (js : List ℕ) :=
  js.toFinset.biUnion (spine final root depth depth)

theorem spineSize (depth h i : ℕ) : (spine final root depth h i).card ≤ h+1 := by
  induction h generalizing i with
  | zero => simp [spine]
  | succ h ih =>
    rw [spine]
    exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (ih _) 1)

theorem neededSize (depth : ℕ) (js : List ℕ) :
    (needed final root depth js).card ≤ js.length * (depth+1) := by
  unfold needed
  refine Finset.card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _i ∈ js.toFinset, (depth+1) := Finset.sum_le_sum fun i _ => spineSize final root depth depth i
    _ = js.toFinset.card * (depth+1) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (List.toFinset_card_le _)

theorem path {depth h i : ℕ}
    (agree : WhirDigestReads.On final sample (spine final root depth h i)) :
    frozen final root depth h i = frozen sample root depth h i := by
  induction h generalizing i with
  | zero => rfl
  | succ h ih =>
    have lower : WhirDigestReads.On final sample (spine final root depth h (i/2)) :=
      fun d hd => agree d (by rw [spine]; exact Finset.mem_insert_of_mem hd)
    have same := lower (frozen final root depth h (i/2)) (by
      cases h <;> simp [spine,frozen])
    rw [frozen,frozen,WhirDigestReads.resolve_eq _ _ same,ih lower]

def Hits (depth k : ℕ) (js : List ℕ) :=
  ∀ i : Fin (2^depth), i.val ∈ js →
    extWord ctx round sample root depth k i = extWord ctx round final root depth k i

theorem ofWindow {js : List ℕ}
    (agree : WhirDigestReads.On final sample (WhirMultiProof.targets final root b)) :
    Hits ctx round sample final root b k js := by
  intro i _
  rw [WhirRootReader.word ctx round final sample root b k agree]

theorem sparse {js : List ℕ}
    (clean : ¬ Collision final)
    (sound : ∀ x d, sample x = some d → final x = some d)
    (cover : ∀ d ∈ needed final root b js, (∃ x, final x = some d) → ∃ y, sample y = some d) :
    Hits ctx round sample final root b k js := by
  intro i hi
  have on : WhirDigestReads.On final sample (spine final root b b i.val) := by
    intro d hd x
    have mem : d ∈ needed final root b js :=
      Finset.mem_biUnion.mpr ⟨_,List.mem_toFinset.mpr hi,hd⟩
    refine ⟨fun yes => ?_,sound x d⟩
    obtain ⟨y,hy⟩ := cover d mem ⟨x,yes⟩
    have eq : x = y := Classical.byContradiction fun ne => clean ⟨x,y,d,ne,yes,sound y d hy⟩
    exact eq.symm ▸ hy
  have same := on (frozen final root b b i.val) (by cases b <;> simp [spine,frozen])
  funext j
  unfold extWord word
  rw [WhirDigestReads.resolve_eq _ _ same,path sample final root on]

theorem selfSafe (clean : ¬ Collision final) : Safe final final root b :=
  ⟨clean,fun ⟨_,_,_,yes,no⟩ => no yes⟩

theorem last (c : Config 12 3 6 39 g)
    (pick : Fin (q+1) → Log (S ⊕ R) → Attempt 12 3)
    (src : Node 9) (e : State K) (tr : Transcript) (p : Final)
    (ctx root : Digest) (old : Cache) (alpha : Fin 3 → K)
    (clean : ¬ Collision (cache step start q u))
    (hit : let t := attempt u tr p ctx root old alpha
           Hits ctx 3 old (cache step start q u) root 12 3
             (positions t.seed t.nonce 12 39 u).mergeSort.dedup)
    (eq : src.root = c.src (extWord ctx 3 old root 12 3))
    (loop : BlockTrace step start q c.profile c.plan c.states c.msg u
      (c.src (extWord ctx 3 old root 12 3)) alpha src.state e)
    (samples : Draws c.profile c.plan c.read u (history step q start u).2 3
      (vertices (inverses c.w 3) (extWord ctx 3 old root 12 3)) alpha)
    (cover : covered step start q pick 39 (attempt u tr p ctx root old alpha) u)
    (ok : Passed u (history step q start u).2 (finish tr p ctx root g c.w alpha e.weight e.sigma) ()) :
    Ends step start q pick c u src := by
  obtain ⟨a,drawOk,rest⟩ := split ok
  obtain ⟨_,authOk,rest⟩ := split rest
  obtain ⟨_,points,dot⟩ := split rest
  obtain ⟨seed,len,pow,order,_⟩ := drawn drawOk
  let ticket := attempt u tr p ctx root old alpha
  have js : (positions ticket.seed ticket.nonce 12 39 u).mergeSort.dedup = a.unique := by
    change (positions (seedPhase (commit p tr) u).run.1 p.nonce 12 39 u).mergeSort.dedup = _
    rw [← seed,← order]
    rfl
  have seedEq : ticket.seed = a.seed := seed.symm
  refine ⟨ticket,e,eq,loop,cover,samples,?_,?_⟩
  · refine ⟨?_,?_,?_⟩
    · rw [seedEq]; exact len
    · rw [seedEq]; exact pow
    intro j hj
    have mem : j ∈ a.unique := by rw [← js]; exact hj
    obtain ⟨i,rfl,eq'⟩ := compared points j mem
    refine ⟨i,rfl,?_⟩
    have wordEq : ticket.word = extWord ctx 3 old root 12 3 := rfl
    rw [wordEq,hit i hj,ext_binding (selfSafe _ _ clean) (auth step start q u authOk) i mem,
      show ticket.alpha = alpha from rfl,eq',WhirCosetEvaluation.pow_eval]
    rfl
  · have checked := (ensured u dot).1
    rw [accumulated] at checked
    change WhirSharedSumcheck.dot e.size (target p) e.weight = e.sigma
    rw [loop.1]
    exact checked

end
end FormalProof4FHE.HasteBoots.WhirMainHits
