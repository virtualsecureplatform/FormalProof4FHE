module
public import FormalProof4FHE.HasteBoots.WhirBlockReader
public import FormalProof4FHE.HasteBoots.WhirReaderBudget

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirDemandConflict
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirMainDemand (Covered Request Demand requests)
open WhirMainHits (Hits)
open WhirMultiProof (Cache)
open WhirMainReconstruct (Caches)
open scoped Classical
noncomputable section

variable {I : Type} (ctx : Digest) (live : I → Prop) (final : I → Cache)

def Compatible (round b k : ℕ) (get : I → Request) :=
  ∀ i j, live i → live j → (get i).point = (get j).point →
    Hits ctx round (final j) (final i) (get i).root b k (get i).indices

theorem reader (round b k : ℕ) (get : I → Request)
    (ok : Compatible ctx live final round b k get) :
    ∃ f : Input → Cache, ∀ i, live i →
      Hits ctx round (f (get i).point) (final i) (get i).root b k (get i).indices := by
  let seen := fun p => ∃ j, live j ∧ p = (get j).point
  refine ⟨fun p => if h : seen p then final (Classical.choose h) else fun _ => none, ?_⟩
  intro i hi
  have h : seen (get i).point := ⟨i,hi,rfl⟩
  simp only [dite_eq_left h]
  exact ok i _ hi (Classical.choose_spec h).1 (Classical.choose_spec h).2

def Coherent (d : I → Demand) :=
  Compatible ctx live final 1 15 4 (fun i => (d i).one) ∧
  Compatible ctx live final 2 13 4 (fun i => (d i).two) ∧
  Compatible ctx live final 3 12 3 (fun i => (d i).three)

theorem plan (d : I → Demand) (ok : Coherent ctx live final d) :
    ∃ maps, ∀ i, live i → Covered ctx (final i) maps (d i) := by
  obtain ⟨f,hf⟩ := reader ctx live final _ _ _ _ ok.1
  obtain ⟨g,hg⟩ := reader ctx live final _ _ _ _ ok.2.1
  obtain ⟨h,hh⟩ := reader ctx live final _ _ _ _ ok.2.2
  exact ⟨⟨f,g,h⟩,fun i hi => ⟨hf i hi,hg i hi,hh i hi⟩⟩

open WhirStageReader (Spec Package Message stages)
open WhirMainStages (Machine bits)
open WhirAuxFork (Parent)
open WhirLookupRegistration (Setup Prelude)
open WhirSharedMachine (history)
open WhirForkVerifier (Output)
open WhirRepresentative (step)
open WhirPreludeCases (tape)
open WhirPacketMass (logs weight)
open WhirMerkleCache (cache)
open WhirExactReader (tested)
open WhirChosenAudit (fails)
open WhirCausalVerifier (program)
open ObservationReplay

abbrev Case := List Observation × Parent
variable {k pl rl : ℕ} (pow18 : Bool) (pr : Digest) (q fuel : ℕ)
    (prog : WhirForkExecution.Check (WhirForkVerifier.Result k))
    (x : Machine k q) {width : Parent → ℕ} (s : (p : Parent) → Spec (width p) rl) (msg : (p : Parent) → Message (s p))
    (bad : Finset (List Observation))

def saved (i : Case) := cache (step k) prog q (tape i.1)

def active (i : Case) :=
  i.1 ∈ logs (step k) prog q ∧ i.1 ∉ bad ∧
  (∃ p, ∃ o : Output k, (history (step k) q prog (tape i.1)).1 = .inr (some (i.2,p,o))) ∧
  WhirMainRaw.Execution (step k) prog (tape i.1) ctx fuel pr (bits pow18) x (s i.2) (msg i.2)

def demand (i : Case) : Demand :=
  if h : WhirMainRaw.Execution (step k) prog (tape i.1) ctx fuel pr (bits pow18) x (s i.2) (msg i.2)
  then (requests _ _ _ _ _ _ _ _ _ _ h).choose
  else ⟨⟨[],0,[]⟩,⟨[],0,[]⟩,⟨[],0,[]⟩⟩

open WhirBlockReader (Consistent criterion)

theorem anchored {i : Case} (hi : active ctx pow18 pr q fuel prog x s msg bad i) :
    WhirMainDemand.Anchored (demand ctx pow18 pr q fuel prog x s msg i) := by
  unfold demand
  rw [dite_eq_left hi.2.2.2]
  exact (requests _ _ _ _ _ _ _ _ _ _ hi.2.2.2).choose_spec.1

def Agrees :=
  Consistent ctx (active ctx pow18 pr q fuel prog x s msg bad)
    (saved q prog) (demand ctx pow18 pr q fuel prog x s msg)

theorem exactAgreement :
    Agrees ctx pow18 pr q fuel prog x s msg bad ↔
    ∃ maps, ∀ i, active ctx pow18 pr q fuel prog x s msg bad i →
      Covered ctx (saved q prog i) maps (demand ctx pow18 pr q fuel prog x s msg i) :=
  criterion _ _ _ _ (fun _ hi => anchored _ _ _ _ _ _ _ _ _ _ hi)

theorem serve (ok : Agrees ctx pow18 pr q fuel prog x s msg bad) :
    ∃ maps, ∀ i, active ctx pow18 pr q fuel prog x s msg bad i →
      WhirMainObserved.Execution (step k) prog (tape i.1) ctx fuel pr (bits pow18) x (s i.2) (msg i.2) maps := by
  obtain ⟨maps,hm⟩ := (exactAgreement _ _ _ _ _ _ _ _ _ _).mp ok
  refine ⟨maps,fun i hi => ?_⟩
  have h := hm i hi
  unfold demand at h
  rw [dite_eq_left hi.2.2.2] at h
  exact (requests _ _ _ _ _ _ _ _ _ _ hi.2.2.2).choose_spec.2 maps h

def lighter (a b : List Observation) :=
  (Finset.exists_min_image ({a,b} : Finset _) weight (by simp)).choose

theorem endpoint (a b : List Observation) :
    (lighter a b = a ∨ lighter a b = b) ∧ weight (lighter a b) ≤ weight a ∧
    weight (lighter a b) ≤ weight b := by
  have h := (Finset.exists_min_image ({a,b} : Finset _) weight (by simp)).choose_spec
  exact ⟨by simpa only [lighter,Finset.mem_insert,Finset.mem_singleton] using h.1,
    h.2 a (by simp),h.2 b (by simp)⟩

theorem symmetric (a b : List Observation) : lighter a b = lighter b a := by
  unfold lighter
  have eq : ({a,b} : Finset _) = {b,a} := by ext t; simp [or_comm]
  simp only [eq]

/-- Charge a lighter endpoint of each incompatible pair, once per log. -/
def charged :=
  let run := active ctx pow18 pr q fuel prog x s msg ∅
  let d := demand ctx pow18 pr q fuel prog x s msg
  (logs (step k) prog q).filter fun t =>
    ∃ i j, run i ∧ run j ∧
      (¬ Consistent ctx (fun a => a = i ∨ a = j) (saved q prog) d) ∧
      t = lighter i.1 j.1

/-- Every charged log admits a pair for which even an arbitrary fixed
reader cannot cover both extracted demands. -/
theorem obstruction {t : List Observation}
    (ht : t ∈ charged ctx pow18 pr q fuel prog x s msg) :
    let run := active ctx pow18 pr q fuel prog x s msg ∅
    let d := demand ctx pow18 pr q fuel prog x s msg
    ∃ i j, run i ∧ run j ∧ t = lighter i.1 j.1 ∧
      ¬ ∃ maps, Covered ctx (saved q prog i) maps (d i) ∧ Covered ctx (saved q prog j) maps (d j) := by
  intro run d
  obtain ⟨_,i,j,hi,hj,no,eq⟩ := Finset.mem_filter.mp ht
  refine ⟨i,j,hi,hj,eq,?_⟩
  rintro ⟨maps,a,b⟩
  apply no
  apply (criterion _ _ _ _ ?_).mpr
  · refine ⟨maps,?_⟩
    rintro u (rfl | rfl)
    · exact a
    · exact b
  · rintro u (rfl | rfl)
    · exact anchored _ _ _ _ _ _ _ _ _ _ hi
    · exact anchored _ _ _ _ _ _ _ _ _ _ hj

theorem retained (sub : charged ctx pow18 pr q fuel prog x s msg ⊆ bad) :
    Agrees ctx pow18 pr q fuel prog x s msg bad := by
  let run := active ctx pow18 pr q fuel prog x s msg bad
  have pair : ∀ i j, run i → run j →
      Consistent ctx (fun a => a = i ∨ a = j) (saved q prog)
        (demand ctx pow18 pr q fuel prog x s msg) := by
    intro i j hi hj
    by_contra h
    have both := fun t (ht : run t) =>
      show active ctx pow18 pr q fuel prog x s msg ∅ t from ⟨ht.1,by simp,ht.2.2⟩
    rcases (endpoint i.1 j.1).1 with le | le
    · exact hi.2.1 (sub (Finset.mem_filter.mpr
        ⟨hi.1,i,j,both i hi,both j hj,h,le.symm⟩))
    · exact hj.2.1 (sub (Finset.mem_filter.mpr
        ⟨hj.1,i,j,both i hi,both j hj,h,le.symm⟩))
  exact ⟨fun i j hi hj => (pair i j hi hj).1 i j (.inl rfl) (.inr rfl),
    fun i j hi hj => (pair i j hi hj).2.1 i j (.inl rfl) (.inr rfl),
    fun i j hi hj => (pair i j hi hj).2.2 i j (.inl rfl) (.inr rfl)⟩

variable {br ks : Setup} {n m pk rr : ℕ} (l : Spec pl rl) (z : Spec pk rr)
    (packets : Parent → Package l z br ks n m k) (y : Machine k q) (lc rc : Digest)

theorem loss
    (left : Agrees lc pow18 pr q fuel prog x (fun p => WhirStageReader.resize l (packets p).leftWidth)
      (fun p => (packets p).left.payload) bad)
    (right : Agrees rc pow18 pr q fuel prog y (fun p => WhirStageReader.resize z (packets p).rightWidth)
      (fun p => (packets p).right.payload) bad) :
    ∃ maps, tested l z pow18 pr q fuel packets x y lc rc prog maps ≤ ∑ a ∈ bad, weight a := by
  obtain ⟨a,ha⟩ := serve _ _ _ _ _ _ _ _ _ _ left
  obtain ⟨b,hb⟩ := serve _ _ _ _ _ _ _ _ _ _ right
  refine ⟨(a,b),Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => bot_le)⟩
  intro t ht
  obtain ⟨mem,parent,p,o,hit,miss⟩ := Finset.mem_filter.mp ht
  by_contra good
  rcases miss with ⟨raw,no⟩ | ⟨raw,no⟩
  · exact no (ha (t,parent) ⟨mem,good,⟨p,o,hit⟩,raw⟩)
  · exact no (hb (t,parent) ⟨mem,good,⟨p,o,hit⟩,raw⟩)

def discarded :=
  charged lc pow18 pr q fuel prog x (fun p => WhirStageReader.resize l (packets p).leftWidth)
    (fun p => (packets p).left.payload) ∪
  charged rc pow18 pr q fuel prog y (fun p => WhirStageReader.resize z (packets p).rightWidth)
    (fun p => (packets p).right.payload)

theorem estimate :
    ∃ maps, tested l z pow18 pr q fuel packets x y lc rc prog maps ≤
      ∑ a ∈ discarded pow18 pr q fuel prog x l z packets y lc rc, weight a := by
  apply loss
  · apply retained
    exact Finset.subset_union_left
  · apply retained
    exact Finset.subset_union_right

open WhirReaderBudget (Budget enough allowance)

theorem budget {index : ℕ} [NeZero k] (attempts : ℕ) (mode : Prelude br ks index k)
    (hq : q ≤ 2^46)
    (small : let start := program pow18 pr q fuel attempts mode (stages l z packets) ctx
             ∑ a ∈ discarded pow18 pr q fuel start x l z packets y lc rc, weight a ≤ allowance) :
    Budget l z pow18 pr q fuel attempts mode packets ctx x y lc rc (1 / 2^81) (1 / 2^80) := by
  apply enough _ _ _ _ _ _ _ _ _ _ _ _ _ _ hq
  obtain ⟨maps,h⟩ := estimate pow18 pr q fuel
    (program pow18 pr q fuel attempts mode (stages l z packets) ctx) x l z packets y lc rc
  exact ⟨maps,h.trans small⟩

end
end FormalProof4FHE.HasteBoots.WhirDemandConflict
