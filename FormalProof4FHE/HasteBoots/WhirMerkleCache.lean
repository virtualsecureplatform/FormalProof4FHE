module
public import FormalProof4FHE.HasteBoots.WhirMultiProof
public import FormalProof4FHE.HasteBoots.OracleMachineExposure

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirMerkleCache

open InputIndexedOracle NativeTranscript OracleMachine WhirSharedMachine WhirMultiProof
open NativeRootMessage (Digest)
open ObservationReplay MeasureTheory ProbabilityTheory OracleHistoryCharge

noncomputable section

def keyOf : Observation → Option Input
  | .start _ => none
  | .output x _ l | .hash x l => if 0 < l.length then some x else none

def keys (l : List Observation) := l.filterMap keyOf

theorem mem_keys (l : List Observation) (x : Input) :
    x ∈ keys l ↔ l.any (exposed x) = true := by
  simp only [keys,List.mem_filterMap,List.any_eq_true]
  apply exists_congr
  intro o
  cases o <;> simp [keyOf,exposed,and_comm]

variable {S A : Type} (step : S → Command S A) (s : S)

def cache (q : ℕ) (u : World) : Cache := fun x =>
  if seen step x q s u then some (block u x 0 64) else none

def reveal (u : World) (x : Input) := Observation.output x 0 (bytes u x 0 64)

def past (q : ℕ) (u : World) : Execution (S ⊕ A) :=
  let h := history step q s u
  WriterT.mk (h.1, h.2.map view ++ (keys h.2).map (reveal u))

theorem truthful_view (q : ℕ) (u : World) :
    Agrees u ((history step q s u).2.map view) := by
  have h := (OracleProgram.run_replay (take (compile step) q (s,[]))).truthful u
  rw [simulation] at h
  exact h

theorem history_eq (q : ℕ) (u v : World)
    (h : Agrees v ((history step q s u).2.map view)) :
    history step q s v = history step q s u := by
  have r := (OracleProgram.run_replay (take (compile step) q (s,[]))).replay u v
  rw [simulation,simulation] at r
  simpa only [unpack] using congrArg original (r h)

theorem reveal_eq (u v : World) (x : Input) (h : Matches v (reveal u x)) :
    block v x 0 64 = block u x 0 64 := by
  simp only [reveal,Matches,bytes,List.length_ofFn,List.ofFn_inj] at h
  exact h

theorem replay (q : ℕ) : Replayable (past step s q) := by
  constructor
  · intro u
    refine (agrees_append _ _ _).mpr ⟨truthful_view step s q u,?_⟩
    intro o ho
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp ho
    simp [Matches,reveal,bytes]
  · intro u v h
    simp only [past,WriterT.run_mk,agrees_append] at *
    rw [history_eq step s q u v h.1]
    congr 2
    apply List.map_congr_left
    intro x hx
    simp only [reveal,bytes,reveal_eq u v x (h.2 _ (List.mem_map.mpr ⟨x,hx,rfl⟩))]

theorem prefix_seen {i j : ℕ} (le : j ≤ i) (u : World) (x : Input)
    (h : seen step x j s u = true) : seen step x i s u = true := by
  obtain ⟨l,hl⟩ := log_prefix step j i le s (shared u)
  unfold seen history at *
  rw [← hl,List.any_append,h,Bool.true_or]

theorem stable {i j : ℕ} (le : j ≤ i) (u v : World)
    (eq : (past step s i v).run = (past step s i u).run) :
    history step j s v = history step j s u ∧ cache step s j v = cache step s j u := by
  have h := (replay step s i).truthful v
  rw [eq] at h
  simp only [past,WriterT.run_mk,agrees_append] at h
  have he := history_eq step s j u v (fun o ho =>
    h.1 o (((log_prefix step j i le s (shared u)).map view).subset ho))
  refine ⟨he,?_⟩
  funext x
  have same : seen step x j s v = seen step x j s u := by unfold seen; rw [he]
  unfold cache
  rw [same]
  by_cases hx : seen step x j s u = true
  · simp only [hx,↓reduceIte]
    exact congrArg some (reveal_eq u v x (h.2 _ (List.mem_map.mpr
      ⟨x,(mem_keys _ _).mpr (prefix_seen step s le u x hx),rfl⟩)))
  · simp [hx]

theorem fresh (i : ℕ) (u : World) (x : Input) (unseen : seen step x i s u = false)
    (p : Fin 64) : (.inl (x,p.val) : Coordinate) ∉ footprint (past step s i u).run.2 := by
  intro h
  obtain ⟨o,ho,hc⟩ := Finset.mem_biUnion.mp h
  have no : x ∉ keys (history step i s u).2 := by
    rw [mem_keys]
    exact Bool.eq_false_iff.mp unseen
  apply no
  rcases List.mem_append.mp (List.mem_toFinset.mp ho) with h|h
  · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
    refine List.mem_filterMap.mpr ⟨a,ha,?_⟩
    cases a <;> simp [view,coordinates] at hc
    · obtain ⟨j,hj,rfl,_⟩ := hc
      simp only [keyOf,ite_eq_left (Nat.zero_lt_of_lt hj)]
    · obtain ⟨hj,rfl⟩ := hc
      simp only [keyOf,ite_eq_left (Nat.zero_lt_of_lt hj)]
  · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
    simp [reveal,coordinates] at hc
    obtain ⟨_,_,rfl,_⟩ := hc
    exact hy

def hit (i : ℕ) (t : World → Finset Digest) : Set World :=
  {u | ∃ x, seen step x i s u = false ∧ first step (history step i s u) = some x ∧
    block u x 0 64 ∈ t u}

theorem charge (i n : ℕ) (t : World → Finset Digest)
    (cap : ∀ u, (t u).card ≤ n)
    (fixed : ∀ u v, (past step s i v).run = (past step s i u).run → t v = t u) :
    law (hit step s i t) ≤ (n : ENNReal) / 2^512 := by
  let P := past step s i
  have rp : Replayable P := replay step s i
  let _inst := histories_countable rp
  let b := (n : ENNReal) / 2^512
  let e := hit step s i t
  have localBound (h : Histories P) : law (fiber P h ∩ e) ≤ law (fiber P h) * b := by
    by_cases hex : (fiber P h ∩ e).Nonempty
    · obtain ⟨u,hu,x,hx,hf,ht⟩ := hex
      have he : fiber P h = {v | (P v).run = (P u).run} := by
        change (P u).run = h.val at hu
        rw [hu]
        rfl
      refine (measure_mono (t := fiber P h ∩ {v | block v x 0 64 ∈ t u}) ?_).trans ?_
      · rintro v ⟨hv,y,_,hy,hy'⟩
        refine ⟨hv,?_⟩
        rw [he] at hv
        rw [(stable step s (le_refl i) u v hv).1,hf] at hy
        cases hy
        rw [fixed u v hv] at hy'
        exact hy'
      · rw [← cond_mul_eq_inter (OracleHistoryCharge.fiber_measurable rp h),he,
          OracleSeedGuessing.fresh_seed_targets rp u x (t u) (fresh step s i u x hx),mul_comm]
        exact mul_le_mul_of_nonneg_left (ENNReal.div_le_div_right (Nat.cast_le.mpr (cap u)) _) bot_le
    · rw [Set.not_nonempty_iff_eq_empty.mp hex,measure_empty]
      exact bot_le
  calc
    law e = law (⋃ h, fiber P h ∩ e) := by rw [← Set.iUnion_inter, fibers_cover, Set.univ_inter]
    _ ≤ ∑' h, law (fiber P h ∩ e) := measure_iUnion_le _
    _ ≤ ∑' h, law (fiber P h) * b := ENNReal.tsum_le_tsum localBound
    _ = b := by rw [ENNReal.tsum_mul_right, ← measure_iUnion (fibers_disjoint P)
                    (OracleHistoryCharge.fiber_measurable rp), fibers_cover, measure_univ, one_mul]

def prior (i : ℕ) (u : World) :=
  (keys (history step i s u).2).toFinset.image fun x => block u x 0 64

theorem prior_card (i : ℕ) (u : World) : (prior step s i u).card ≤ i :=
  Finset.card_image_le.trans ((List.toFinset_card_le _).trans
    ((List.length_filterMap_le _ _).trans (OracleMachineExposure.log_length_le step i s (shared u))))

theorem cache_eq (i : ℕ) (u : World) (x : Input) (d : Digest) :
    cache step s i u x = some d ↔ seen step x i s u = true ∧ block u x 0 64 = d := by
  simp [cache]

theorem prior_mem (i : ℕ) (u : World) (d : Digest) :
    d ∈ prior step s i u ↔ ∃ x, cache step s i u x = some d := by
  simp only [prior,Finset.mem_image,List.mem_toFinset,mem_keys,cache_eq,seen]

theorem onset (q : ℕ) (u : World) (x : Input) (h : seen step x q s u = true) :
    ∃ i : Fin q, seen step x i s u = false ∧ seen step x (i.val+1) s u = true ∧
      first step (history step i s u) = some x := by
  induction q with
  | zero =>
    unfold seen history at h
    rw [zero_log] at h
    contradiction
  | succ q ih =>
    cases hp : seen step x q s u with
    | true =>
      obtain ⟨i,hi⟩ := ih hp
      exact ⟨i.castSucc,hi⟩
    | false =>
      refine ⟨⟨q,by omega⟩,hp,h,just_exposed step (history step q s u) x u hp ?_⟩
      unfold seen history at h hp
      rw [take_resume,OracleProgram.run_bind,ObservationReplay.run_bind] at h
      unfold history
      simpa only [List.any_append,hp,Bool.false_or] using h

variable (j : ℕ) (pick : ((S ⊕ A) × List Observation) → Cache → Finset Digest)

def chosen (u : World) := pick (history step j s u) (cache step s j u)

def avoid (i : ℕ) (u : World) :=
  if j ≤ i then chosen step s j pick u else prior step s i u

theorem collision_hit (u : World) (h : Collision (cache step s j u)) :
    ∃ i : Fin j, u ∈ hit step s i (avoid step s j pick i) := by
  obtain ⟨x,y,d,ne,hx,hy⟩ := h
  rw [cache_eq] at hx hy
  obtain ⟨a,ha,ha',fa⟩ := onset step s j u x hx.1
  obtain ⟨b,hb,hb',fb⟩ := onset step s j u y hy.1
  rcases lt_trichotomy a.val b.val with lt|eq|gt
  · refine ⟨b,y,hb,fb,?_⟩
    rw [avoid,ite_eq_right (Nat.not_le.mpr b.isLt),prior_mem]
    exact ⟨x,(cache_eq _ _ _ _ _ _).mpr ⟨prefix_seen step s lt u x ha',hx.2.trans hy.2.symm⟩⟩
  · rw [eq,fb] at fa
    exact False.elim (ne (Option.some.inj fa.symm))
  · refine ⟨a,x,ha,fa,?_⟩
    rw [avoid,ite_eq_right (Nat.not_le.mpr a.isLt),prior_mem]
    exact ⟨y,(cache_eq _ _ _ _ _ _).mpr ⟨prefix_seen step s gt u y hb',hy.2.trans hx.2.symm⟩⟩

theorem adds_hit (q : ℕ) (u : World)
    (h : Adds (cache step s j u) (cache step s q u) (chosen step s j pick u)) :
    ∃ i : Fin q, u ∈ hit step s i (avoid step s j pick i) := by
  obtain ⟨x,d,hd,hx,hno⟩ := h
  unfold Ne at hno
  rw [cache_eq] at hx hno
  obtain ⟨i,hi,hafter,hfirst⟩ := onset step s q u x hx.1
  have le : j ≤ i.val := by
    by_contra! lt
    exact hno ⟨prefix_seen step s lt u x hafter,hx.2⟩
  refine ⟨i,x,hi,hfirst,?_⟩
  rwa [avoid,ite_eq_left le,hx.2]

theorem bound (q n : ℕ) (le : j ≤ q) (cap : ∀ u, (chosen step s j pick u).card ≤ n) :
    law {u | Collision (cache step s j u) ∨
      Adds (cache step s j u) (cache step s q u) (chosen step s j pick u)} ≤
    (q : ENNReal) * ((max j n : ℕ) / (2 : ENNReal)^512) := by
  let e (i : Fin q) := hit step s i (avoid step s j pick i)
  refine (measure_mono ?_).trans ((measure_iUnion_fintype_le law e).trans ?_)
  · intro u h
    apply Set.mem_iUnion.mpr
    rcases h with h|h
    · obtain ⟨i,hi⟩ := collision_hit step s j pick u h
      exact ⟨i.castLE le,hi⟩
    · exact adds_hit step s j pick q u h
  · have localBound (i : Fin q) : law (e i) ≤ (max j n : ℕ) / (2 : ENNReal)^512 := by
      apply charge
      · intro u
        unfold avoid
        split
        · exact (cap u).trans (le_max_right _ _)
        · exact (prior_card step s i u).trans (by omega)
      · intro u v eq
        unfold avoid
        split
        · rename_i hj
          obtain ⟨a,b⟩ := stable step s hj u v eq
          rw [chosen,chosen,a,b]
        · ext d
          rw [prior_mem,prior_mem,(stable step s (le_refl i.val) u v eq).2]
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.univ) (fun i _ => localBound i)

theorem safety (q depth : ℕ) (le : j ≤ q)
    (root : ((S ⊕ A) × List Observation) → Cache → Digest) :
    law {u | ¬ Safe (cache step s j u) (cache step s q u)
      (root (history step j s u) (cache step s j u)) depth} ≤
    (q : ENNReal) * ((max j (2^(depth+1)-1) : ℕ) / (2 : ENNReal)^512) := by
  refine (measure_mono ?_).trans (bound step s j (fun h c => targets c (root h c) depth)
    q _ le (fun _ => target_bound _ _ _))
  intro u h
  by_contra! he
  exact h ⟨fun c => he (.inl c),fun c => he (.inr c)⟩

/- Stop on the first matching machine prefix, defaulting to the last
prefix. This choice uses the original machine log, without extra reveals. -/
variable (stop : ℕ → ((S ⊕ A) × List Observation) → Prop)

theorem exists_cut (q : ℕ) (u : World) :
    ∃ i, i = q ∨ stop i (history step i s u) := ⟨q,.inl rfl⟩

open scoped Classical in
def cut (q : ℕ) (u : World) := Nat.find (exists_cut step s stop q u)

theorem cut_le (q : ℕ) (u : World) : cut step s stop q u ≤ q := by
  classical
  exact Nat.find_min' (exists_cut step s stop q u) (.inl rfl)

theorem cut_stable (q i : ℕ) (u v : World)
    (eq : (past step s i v).run = (past step s i u).run) (le : cut step s stop q u ≤ i) :
    cut step s stop q v = cut step s stop q u := by
  classical
  have aux (w z : World) (same : (past step s i z).run = (past step s i w).run)
      (le : cut step s stop q w ≤ i) : cut step s stop q z ≤ cut step s stop q w := by
    apply Nat.find_min' (exists_cut step s stop q z)
    rw [(stable step s le w z same).1]
    exact Nat.find_spec (exists_cut step s stop q w)
  have h := aux u v eq le
  exact le_antisymm h (aux v u eq.symm (h.trans le))

theorem adaptive_bound (q n : ℕ)
    (cap : ∀ u, (chosen step s (cut step s stop q u) pick u).card ≤ n) :
    law {u | let k := cut step s stop q u
             Collision (cache step s k u) ∨
             Adds (cache step s k u) (cache step s q u) (chosen step s k pick u)} ≤
    (q : ENNReal) * ((max q n : ℕ) / (2 : ENNReal)^512) := by
  let k := cut step s stop q
  let t := fun (i : ℕ) (u : World) => avoid step s (k u) pick i u
  let e (i : Fin q) := hit step s i (t i)
  refine (measure_mono ?_).trans ((measure_iUnion_fintype_le law e).trans ?_)
  · intro u h
    apply Set.mem_iUnion.mpr
    rcases h with h|h
    · obtain ⟨i,x,hx,hf,ht⟩ := collision_hit step s (k u) pick u h
      exact ⟨i.castLE (cut_le step s stop q u),x,hx,hf,ht⟩
    · obtain ⟨i,x,hx,hf,ht⟩ := adds_hit step s (k u) pick q u h
      exact ⟨i,x,hx,hf,ht⟩
  · have localBound (i : Fin q) : law (e i) ≤ (max q n : ℕ) / (2 : ENNReal)^512 := by
      apply charge
      · intro u
        unfold t avoid
        split
        · exact (cap u).trans (le_max_right _ _)
        · exact (prior_card step s i u).trans (i.isLt.le.trans (le_max_left _ _))
      · intro u v eq
        unfold t avoid
        by_cases hu : k u ≤ i.val
        · have hv : k v = k u := cut_stable step s stop q i u v eq hu
          obtain ⟨a,b⟩ := stable step s hu u v eq
          rw [hv,ite_eq_left hu,ite_eq_left hu,chosen,chosen,a,b]
        · have hv : ¬ k v ≤ i.val := by
            intro h
            exact hu ((cut_stable step s stop q i v u eq.symm h).le.trans h)
          rw [ite_eq_right hv,ite_eq_right hu]
          ext d
          rw [prior_mem,prior_mem,(stable step s (le_refl i.val) u v eq).2]
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.univ) (fun i _ => localBound i)

theorem adaptive_safety (q depth : ℕ)
    (root : ((S ⊕ A) × List Observation) → Cache → Digest) :
    law {u | let k := cut step s stop q u
             ¬ Safe (cache step s k u) (cache step s q u)
               (root (history step k s u) (cache step s k u)) depth} ≤
    (q : ENNReal) * ((max q (2^(depth+1)-1) : ℕ) / (2 : ENNReal)^512) := by
  refine (measure_mono ?_).trans (adaptive_bound step s (fun h c => targets c (root h c) depth)
    stop q _ (fun _ => target_bound _ _ _))
  intro u h
  by_contra he
  exact h ⟨fun c => he (.inl c),fun c => he (.inr c)⟩

/-- Covers the public digest and every node of the recovered tree
together, including the case where the public digest is a tree root. -/
def protectedSet (ctx commit : Digest) (depth : ℕ) (old : Cache) :=
  insert commit (targets old (metadata ctx old commit).tree depth)

theorem protected_card (ctx commit : Digest) (depth : ℕ) (old : Cache) :
    (protectedSet ctx commit depth old).card ≤ 2^(depth+1) := by
  unfold protectedSet
  refine (Finset.card_insert_le _ _).trans ?_
  have h := target_bound old (metadata ctx old commit).tree depth
  have pos : 0 < 2^(depth+1) := by positivity
  omega

def BoundOpenings (ctx commit : Digest) (depth : ℕ) (old final : Cache) :=
  ∀ (P : Type) (encode : ℕ → P → Input) (fallback : P) (opened : ℕ → P)
    (desc : Descriptor) (indices : List ℕ) (aux : List Digest),
    (∀ i, Function.Injective (encode i)) →
    BoundTo ctx final commit desc →
    Verified encode opened final desc.tree depth indices aux →
    metadata ctx old commit = desc ∧
    ∀ i ∈ indices, word encode fallback old desc.tree depth i = opened i

theorem openings {ctx commit : Digest} {depth : ℕ} {old final : Cache} (pos : 0 < depth)
    (unique : ¬ Collision old) (fixed : ¬ Adds old final (protectedSet ctx commit depth old)) :
    BoundOpenings ctx commit depth old final := by
  intro P encode fallback opened desc indices aux inj link ok
  have safe : Safe old final commit 0 := by
    refine ⟨unique,?_⟩
    rintro ⟨x,d,hd,hf,ho⟩
    have he : d = commit := by simpa [targets,frozen] using hd
    exact fixed ⟨x,d,Finset.mem_insert.mpr (.inl he),hf,ho⟩
  have descriptorEq := bound_descriptor encode opened safe pos link ok
  refine ⟨descriptorEq,binding encode opened fallback inj ⟨unique,?_⟩ ok⟩
  rintro ⟨x,d,hd,hf,ho⟩
  exact fixed ⟨x,d,Finset.mem_insert.mpr (.inr (by rwa [descriptorEq])),hf,ho⟩

theorem adaptive_openings (q depth : ℕ) (pos : 0 < depth)
    (ctx commit : ((S ⊕ A) × List Observation) → Digest) :
    law {u | let k := cut step s stop q u
             let h := history step k s u
             ¬ BoundOpenings (ctx h) (commit h) depth (cache step s k u) (cache step s q u)} ≤
    (q : ENNReal) * ((max q (2^(depth+1)) : ℕ) / (2 : ENNReal)^512) := by
  refine (measure_mono ?_).trans (adaptive_bound step s
    (fun h => protectedSet (ctx h) (commit h) depth) stop q _ (fun _ => protected_card _ _ _ _))
  intro u h
  by_contra he
  exact h (openings pos (fun c => he (.inl c)) (fun c => he (.inr c)))

end
end FormalProof4FHE.HasteBoots.WhirMerkleCache
