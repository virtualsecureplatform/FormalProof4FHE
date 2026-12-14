module
public import FormalProof4FHE.HasteBoots.WhirRegisteredAudit

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirUniqueScalar
open InputIndexedOracle NativeTranscript ObservationReplay MeasureTheory
open NativeRootMessage (Digest)
open WhirSharedMachine (history shared first)
open WhirStoppedCache (before)
open WhirMerkleCache (past cut cut_le exists_cut onset)
open WhirRowSearch (streamKey)
open WhirRowReplay (collect scalarOf collect_done)
open WhirGoldFour (K)
open WhirGamma (completed completed_observed)
open WhirParameters (goldExt4Size)
open scoped Classical
noncomputable section

variable {S R : Type} (step : S → OracleMachine.Command S R) (start : S)
    (q : ℕ) (pr : Digest) (tag : Input)

def decode (x : Option Input) : Input :=
  if h : ∃ pre, x = some (streamKey pr tag pre) then h.choose else []

theorem decoded (pre : Input) : decode pr tag (some (streamKey pr tag pre)) = pre := by
  have h : ∃ a, some (streamKey pr tag pre) = some (streamKey pr tag a) := ⟨pre,rfl⟩
  rw [decode,dite_eq_left h]
  exact WhirRowSearch.injective pr tag (Option.some.inj h.choose_spec.symm)

/-- Read only the history strictly before exposing the target stream. -/
def earlier (i : Fin q) (x : Input) (w : World) : Execution (Option Input) :=
  let j := before step start q x w
  WriterT.mk (first step (history step (min i.val j) start w),(past step start j w).run.2)

theorem replay (i : Fin q) (x : Input) : Replayable (earlier step start q i x) := by
  constructor
  · intro u
    exact (WhirMerkleCache.replay step start _).truthful u
  · intro u v h
    let j := before step start q x u
    have eq := (WhirMerkleCache.replay step start j).replay u v h
    have same : before step start q x v = j :=
      WhirMerkleCache.cut_stable step start _ q j u v eq le_rfl
    simp only [earlier,WriterT.run_mk,same]
    rw [(WhirMerkleCache.stable step start (min_le_right i.val j) u v eq).1,eq]

def read (fuel : ℕ) (target : Input) (x : Option Input) (u : World) : Execution K :=
  let p := decode pr tag x
  if p = target then pure 0 else do
    let st ← collect pr tag fuel p u
    return scalarOf st

def inspect (i : Fin q) (fuel : ℕ) (target : Input) (u : World) : Execution K := do
  let key ← earlier step start q i (streamKey pr tag target) u
  read pr tag fuel target key u

theorem certified (i : Fin q) (fuel : ℕ) (target : Input) :
    Replayable (inspect step start q pr tag i fuel target) := by
  apply bind_replay (replay step start q i _)
  intro x
  unfold read
  by_cases h : decode pr tag x = target
  · simp only [h,ite_true]
    exact pure_replay _
  · simp only [ite_eq_right h]
    exact bind_replay (OracleProgram.run_replay _) (fun _ => pure_replay _)

theorem safe (i : Fin q) (fuel : ℕ) (target : Input) (u : World) :
    CausalStreamExposure.seen (inspect step start q pr tag i fuel target u).run.2
      (streamKey pr tag target) = false := by
  let x := streamKey pr tag target
  have free : CausalStreamExposure.seen (earlier step start q i x u).run.2 x = false :=
    WhirStoppedCache.safe step start q x u
  simp only [inspect,run_bind,read]
  split
  · simpa only [CanonicalTranscriptSampler.run_pure,List.append_nil] using free
  next h =>
    simp only [collect,NativeFieldVector.run_collect,run_bind,CanonicalTranscriptSampler.run_pure,
      List.append_nil]
    apply NativeFieldObservationScope.unseen_after_collect _ _ _ _ _ _ free
    exact fun eq => h (WhirRowSearch.injective pr tag eq)

theorem atCut {x : Input} {u : World} (seen : WhirSharedMachine.seen step x q start u = true) :
    before step start q x u < q ∧
    first step (history step (before step start q x u) start u) = some x := by
  obtain ⟨i,_,_,hi⟩ := onset step start q u x seen
  have atFirst (stop : ℕ → ((S ⊕ R) × List Observation) → Prop)
      (atI : stop i (history step i start u)) :
      cut step start stop q u < q ∧
        stop (cut step start stop q u) (history step (cut step start stop q u) start u) := by
    have le : cut step start stop q u ≤ i.val := Nat.find_min' (exists_cut step start stop q u) (.inr atI)
    exact ⟨le.trans_lt i.isLt,
      (Nat.find_spec (exists_cut step start stop q u)).resolve_left (le.trans_lt i.isLt).ne⟩
  exact atFirst (fun _ h => first step h = some x) hi

variable {u : World} {p r s t : Input} {z : K}

theorem previous
    (a : completed pr tag p r z (shared u) (history step q start u).2)
    (le : before step start q (streamKey pr tag p) u ≤ before step start q (streamKey pr tag s) u)
    (ne : p ≠ s) :
    ∃ i : Fin q, ∃ n, ∀ f ≥ n, (inspect step start q pr tag i f s u).run.1 = z := by
  obtain ⟨lt,key⟩ := atCut step start q (completed_observed step start pr q a).1
  obtain ⟨n,st,done,rfl,_⟩ := a
  refine ⟨⟨_,lt⟩,n,fun f hf => ?_⟩
  simp only [inspect,run_bind,earlier,WriterT.run_mk,min_eq_left le,key,read,decoded,ite_eq_right ne,
    CanonicalTranscriptSampler.run_pure,collect_done pr tag f hf done]

def Unique (w : World) :=
  ∀ p r s t z, completed pr tag p r z (shared w) (history step q start w).2 →
    completed pr tag s t z (shared w) (history step q start w).2 → p = s

def risk (q : ℕ) := (q : ENNReal) * ((q : ENNReal) * (1 / goldExt4Size))

theorem singleton {F : Type} [Fintype F] (v : F) (P : F → Prop)
    [DecidablePred P] (eq : ∀ x, P x → v = x) : (Finset.univ.filter P).card ≤ 1 :=
  Finset.card_le_one.mpr fun x hx y hy =>
    (eq x (Finset.mem_filter.mp hx).2).symm.trans (eq y (Finset.mem_filter.mp hy).2)

theorem bound :
    ∃ exc : Set World, law exc ≤ risk q ∧ ∀ w ∉ exc, Unique step start q pr tag w := by
  have one (i : Fin q) := WhirGamma.trials step start pr q tag
    (inspect step start q pr tag i) (certified step start q pr tag i)
    (safe step start q pr tag i) (fun _ v x => v = x) 1
    (fun _ v => singleton v _ (fun _ h => h))
  choose e size good using one
  refine ⟨⋃ i, e i,(measure_iUnion_fintype_le law _).trans ?_,?_⟩
  · simpa only [risk,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_one]
      using Finset.sum_le_sum (s := Finset.univ) (fun i _ => size i)
  intro w hw p r s t z a b
  by_contra ne
  rcases le_total (before step start q (streamKey pr tag p) w)
      (before step start q (streamKey pr tag s) w) with le|le
  · obtain ⟨i,h⟩ := previous step start q pr tag a le ne
    exact good i w (fun m => hw (Set.mem_iUnion.mpr ⟨i,m⟩)) s z
      (completed_observed step start pr q b) z h rfl
  · obtain ⟨i,h⟩ := previous step start q pr tag b le (Ne.symm ne)
    exact good i w (fun m => hw (Set.mem_iUnion.mpr ⟨i,m⟩)) p z
      (completed_observed step start pr q a) z h rfl

end
end FormalProof4FHE.HasteBoots.WhirUniqueScalar
