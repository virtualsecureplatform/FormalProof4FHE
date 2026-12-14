module
public import FormalProof4FHE.HasteBoots.WhirGkrTrials

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirGkrMemory
open WhirGoldFour (K)
open WhirDeltaParent (Parent Observed child lookup cached child_header quoted decoded key read)
open WhirCacheAgreement (Commitments All Protected oldAt)
open WhirSharedMachine (shared history)
open WhirMerkleCache (cache protectedSet protected_card)
open WhirMultiProof (Cache)
open WhirBatchBridge (Data Mask table packet base_same)
open WhirPriorScalars (Request View rate)
open WhirEtaBase (Extraction)
open WhirOodBinding (Config)
open NativeRootMessage (Digest)
open InputIndexedOracle NativeTranscript MeasureTheory Finset
open ObservationReplay
open WhirPriorScalars (scan scan_safe scan_replay)
open WhirRowSearch (streamKey)
open scoped Classical
noncomputable section

open WhirSeedOrder (Ordered)
open WhirStoppedCache (frozenCache)
open WhirDeltaTransfer (roots)
open WhirGkrTrials (Test Listed)
open WhirCandidateLedger (Slot)
open WhirLedgerCandidates (memory)

variable {S R : Type} (step : S → OracleMachine.Command S R) (start : S) (q : ℕ)
    (pr : Digest) (tag : Input) (p : Parent) (u : World)

theorem bind_parent (ord : Ordered step start q (read pr) u)
    (obs : Observed pr p u step start q) {pre post : Input} {z : WhirGoldFour.K}
    (pref : (child pr p u).input <+: pre)
    (done : WhirGamma.completed pr tag pre post z (shared u) (history step q start u).2) :
    lookup pr p.early.length (WhirCacheAgreement.oldAt step start q pr tag pre u) pre = p := by
  obtain ⟨more,rfl⟩ := pref
  let pre := (child pr p u).input ++ more
  let x := streamKey pr tag pre
  have atPre (ys : Input) : read pr ((child pr p u).input ++ ys) = block u (key pr p) 0 64 := by
    obtain ⟨rest,h⟩ := child_header pr p u
    rw [h,List.append_assoc,quoted]
  have atKey : read pr x = block u (key pr p) 0 64 := by
    unfold x pre
    rw [WhirAuxFork.prefix_key,List.append_assoc,atPre]
  have h := cached pr p u step start q obs
  rw [← atKey] at h
  have found := (ord x _ (WhirGamma.completed_observed step start pr q done).1 h).2
  change lookup pr p.early.length (frozenCache step start q x u) pre = p
  rw [lookup,show read pr pre = read pr x from (atPre more).trans atKey.symm,found,decoded]

variable (ctx : Digest) (index : ℕ)
def Bound (u : World) :=
  ∀ p : Parent, p.early.length = index → Observed pr p u step start q →
  ∀ pre post z, (child pr p u).input <+: pre →
    WhirGamma.completed pr tag pre post z (shared u) (history step q start u).2 →
    let old := oldAt step start q pr tag pre u
    lookup pr index old pre = p ∧ All (roots ctx p) old (cache step start q u)

theorem protect :
    ∃ exc : Set World, law exc ≤ WhirForkCache.budget q ∧
      ∀ u ∉ exc, Bound step start q pr tag ctx index u := by
  let choose := fun h old => roots ctx (lookup pr index old (WhirRowReplay.select pr tag step h))
  let bad (j : Fin 4) (i : Fin q) := {w |
    let old := cache step start i w
    let c := choose (history step i start w) old
    ¬ Protected old (cache step start q w) c.ctx (c.roots j) 15}
  have each (j : Fin 4) : law (⋃ i, bad j i) ≤ WhirCacheAgreement.risk q := by
    refine (measure_iUnion_fintype_le law _).trans ?_
    have one (i : Fin q) : law (bad j i) ≤
        (q : ENNReal) * ((max q (2^16) : ℕ) / (2 : ENNReal)^512) := by
      refine (measure_mono ?_).trans ((WhirMerkleCache.bound step start i
        (fun h old => protectedSet (choose h old).ctx ((choose h old).roots j) 15 old)
        q (max q (2^16)) i.isLt.le
        (fun _ => (protected_card _ _ _ _).trans (le_max_right _ _))).trans ?_)
      · intro w h
        by_contra no
        exact h ⟨fun c => no (.inl c),fun c => no (.inr c)⟩
      rw [max_eq_right (i.isLt.le.trans (le_max_left q (2^16)))]
    simpa only [WhirCacheAgreement.risk,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
      sum_le_sum (s := univ) (fun i _ => one i)
  obtain ⟨e,sz,ord⟩ := WhirSeedOrder.order step start q (WhirDeltaParent.read pr)
  refine ⟨e ∪ ⋃ j, ⋃ i, bad j i,(measure_union_le _ _).trans
    (add_le_add sz ((measure_iUnion_fintype_le law _).trans ?_)),?_⟩
  · simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] using
      sum_le_sum (s := univ) (fun j _ => each j)
  intro u out p len obs pre post z pref done old
  have found := bind_parent step start q pr tag p u (ord u (fun h => out (.inl h))) obs pref done
  rw [len] at found
  refine ⟨found,WhirCacheAgreement.extends_final step start q _ u,?_⟩
  intro j
  obtain ⟨i,sel,eq⟩ := WhirCacheAgreement.probe_prefix step start q pr tag pre u
    (WhirGamma.completed_observed step start pr q done).1
  by_contra no
  apply out
  right
  apply Set.mem_iUnion.mpr
  refine ⟨j,Set.mem_iUnion.mpr ⟨i,?_⟩⟩
  simp only [bad,choose,Set.mem_ofPred_eq,sel,← eq,found]
  exact no


open WhirOtp (Memory)

variable {g b d : ℕ} (cfg : Config 15 2 13 106 g)

/-- The source decoder sees the parent, the frozen hash cache and
previous scalar requests. The auxiliary mask is supplied separately. -/
structure Source (b d : ℕ) where
  size : Input → ℕ
  plan : (pre : Input) → Fin (size pre) → Request
  decode : Parent → Cache → (pre : Input) → View (size pre) → Fin b → Memory → Test d

variable (src : Source b d)

def entries (old : Cache) (pre : Input) (v : View (src.size pre)) :
    Fin (b * 2^36) → Test d :=
  let par := lookup pr index old pre
  let t := table cfg (roots ctx par) old ⟨0,0⟩
  fun i =>
    let pair : Fin b × Slot := finProdFinEquiv.symm i
    src.decode par old pre v pair.1 (memory t 0 pair.2)

def inspect (f : ℕ) (pre : Input) (w : World) : Execution (Fin (b * 2^36) → Test d) := do
  let old ← WhirStoppedCache.inspect step start q (streamKey pr tag pre) w
  let v ← scan pr f pre (src.plan pre) w
  return entries pr ctx index cfg src old pre v

def reader : WhirGkrTrials.Reader pr tag (b * 2^36) d where
  read := inspect step start q pr tag ctx index cfg src
  replay := by
    intro f pre
    apply bind_replay (WhirStoppedCache.inspect_replay step start q _)
    intro c
    exact bind_replay (scan_replay pr f pre _) (fun _ => pure_replay _)
  safe := by
    intro f pre w
    simp only [inspect,ObservationReplay.run_bind,CanonicalTranscriptSampler.run_pure,List.append_nil]
    rw [show ∀ l r x, CausalStreamExposure.seen (l ++ r) x =
      (CausalStreamExposure.seen l x || CausalStreamExposure.seen r x) by
        intros; simp [CausalStreamExposure.seen],WhirStoppedCache.safe,scan_safe,Bool.false_or]

open NativeFieldVector (State execute advance)
theorem decreases (p n : ℕ) (s : State) :
    (execute p n s u).1.remaining ≤ s.remaining ∧
    ((execute p n s u).1.remaining = s.remaining → (execute p n s u).1.values = s.values) := by
  induction n generalizing s with
  | zero => exact ⟨le_rfl,fun _ => rfl⟩
  | succ n ih =>
    by_cases done : s.remaining = 0
    · rw [NativeFieldVector.execute_complete _ _ _ _ done]
      exact ⟨le_rfl,fun _ => rfl⟩
    let trial := (CanonicalTranscriptSampler.executePrefix p 1 s.phase u).1
    have h := ih (advance p s trial)
    rw [execute,ite_eq_right done]
    change (execute p n (advance p s trial) u).1.remaining ≤ _ ∧
      ((execute p n (advance p s trial) u).1.remaining = _ →
        (execute p n (advance p s trial) u).1.values = _)
    have le := h.1
    have hv := h.2
    cases e : trial.accepted with
    | none => simp only [advance,e] at *; exact ⟨le,hv⟩
    | some x =>
      have lt : (advance p s trial).remaining < s.remaining := by
        simp only [advance,e]
        omega
      exact ⟨le.trans lt.le,fun eq => False.elim ((le.trans_lt lt).ne eq)⟩

theorem settles (p : ℕ) (s : State) :
    ∃ N, ∀ f ≥ N, (execute p f s u).1.values = (execute p N s u).1.values := by
  let r := fun n => (execute p n s u).1.remaining
  have ex : ∃ l, ∃ n, r n = l := ⟨r 0,0,rfl⟩
  obtain ⟨N,hn⟩ := Nat.find_spec ex
  refine ⟨N,?_⟩
  intro f hf
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hf
  have lower : r N ≤ r (N+k) := hn.le.trans (Nat.find_min' ex ⟨N+k,rfl⟩)
  unfold r at lower
  rw [NativeFieldVector.execute_add] at lower ⊢
  have h := decreases u p k (execute p N s u).1
  exact h.2 (le_antisymm h.1 lower)

/-- Even unused speculative requests stabilize, including streams on
which the collector never obtains a complete extension element. -/
theorem view (pre : Input) {n : ℕ} (plan : Fin n → Request) :
    ∃ v N, ∀ f ≥ N, (scan pr f pre plan u).run.1 = v := by
  induction n with
  | zero => exact ⟨fun _ => 0,0,fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨v,N,h⟩ := ih (Fin.tail plan)
    have one : ∃ x M, ∀ f ≥ M, (WhirPriorScalars.readOne pr f pre (plan 0) u).run.1 = x := by
      unfold WhirPriorScalars.readOne
      split
      · let s := NativeFieldVector.initial (WhirRowSearch.source pr (plan 0).tag (pre.take (plan 0).pos)) 4
        obtain ⟨M,k⟩ := settles u NativeFields.goldilocksModulus s
        refine ⟨WhirRowReplay.scalarOf (execute NativeFields.goldilocksModulus M s u).1,M,?_⟩
        intro f hf
        simp only [ObservationReplay.run_bind,CanonicalTranscriptSampler.run_pure,
          WhirRowReplay.collect,NativeFieldVector.run_collect,WhirRowReplay.scalarOf]
        exact congrArg (TypedFieldRequest.scalarValue WhirGoldFour.basis) (k f hf)
      · exact ⟨0,0,fun _ _ => rfl⟩
    obtain ⟨x,M,hx⟩ := one
    refine ⟨Fin.cons x v,max M N,?_⟩
    intro f hf
    obtain ⟨l,r⟩ := max_le_iff.mp hf
    simp only [scan,ObservationReplay.run_bind,CanonicalTranscriptSampler.run_pure,hx f l,h f r]


def Matches (pre : Input) (a : Memory) (t : Test d) :=
  ∃ N, ∀ f ≥ N, ∃ j, src.decode p (oldAt step start q pr tag pre u) pre
    (scan pr f pre (src.plan pre) u).run.1 j a = t

variable {c : Commitments} {late : Cache} {data : Data} {beta : K} {mask : Mask}

theorem listed (ok : Bound step start q pr tag ctx index u)
    (len : p.early.length = index) (obs : Observed pr p u step start q)
    {pre post : Input} {x : K}
    (pref : (child pr p u).input <+: pre)
    (done : WhirGamma.completed pr tag pre post x (shared u) (history step q start u).2)
    (domain : c.ctx = ctx) (root : c.roots 0 = p.aux)
    (held : All c late (cache step start q u))
    (e : Extraction ((packet c late data beta mask).frame cfg)) {t : Test d}
    (h : Matches step start q pr tag p u src pre (e.base 0) t) :
    Listed pr u (reader step start q pr tag ctx index cfg src) pre t := by
  obtain ⟨found,early⟩ := ok p len obs pre post x pref done
  let old := oldAt step start q pr tag pre u
  let tab := table cfg (roots ctx p) old ⟨0,0⟩
  have same := WhirDeltaTransfer.same ctx cfg domain 0 (p := p) root early held data beta mask
  obtain ⟨i,mem⟩ := WhirDeltaGroups.covers (t := tab) 0 e rfl same
  obtain ⟨v,N,hN⟩ := view pr u pre (src.plan pre)
  obtain ⟨M,get⟩ := h
  obtain ⟨j,eq⟩ := get (max N M) (le_max_right _ _)
  rw [hN _ (le_max_left _ _)] at eq
  refine ⟨entries pr ctx index cfg src old pre v,⟨N,?_⟩,finProdFinEquiv (j,i),?_⟩
  · intro f hf
    simp only [reader,inspect,ObservationReplay.run_bind,CanonicalTranscriptSampler.run_pure,hN f hf]
    rfl
  · change lookup pr index old pre = p at found
    simp only [entries,found,Equiv.symm_apply_apply]
    change src.decode p old pre v j (memory tab 0 i) = t
    rw [mem]
    exact eq
end
end FormalProof4FHE.HasteBoots.WhirGkrMemory
