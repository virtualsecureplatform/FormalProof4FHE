module
public import FormalProof4FHE.HasteBoots.WhirDeltaParent

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirDeltaTransfer
open WhirGoldFour (K)
open WhirMultiplicity (Registration Balanced)
open WhirDeltaGroups (Separated atDelta bad small)
open WhirDeltaParent (Parent Observed child deltaTag lookup)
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

variable {S R : Type} (step : S → OracleMachine.Command S R) (start : S) (q : ℕ)
    (pr ctx : Digest) (index : ℕ)

/-- Only the auxiliary and the current multiplicity root are needed at delta. -/
def roots (p : Parent) : Commitments :=
  ⟨ctx,fun i => if i = 0 then p.aux else p.mult⟩

def Bound (u : World) :=
  ∀ p : Parent, p.early.length = index → Observed pr p u step start q →
  ∀ pre post z, (child pr p u).input <+: pre →
    WhirGamma.completed pr deltaTag pre post z (shared u) (history step q start u).2 →
    let old := oldAt step start q pr deltaTag pre u
    lookup pr index old pre = p ∧ All (roots ctx p) old (cache step start q u)

theorem protect :
    ∃ exc : Set World, law exc ≤ WhirForkCache.budget q ∧
      ∀ u ∉ exc, Bound step start q pr ctx index u := by
  let choose := fun h old => roots ctx (lookup pr index old (WhirRowReplay.select pr deltaTag step h))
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
  have found := WhirDeltaParent.bind_parent pr p u step start q (ord u (fun h => out (.inl h))) obs pref done
  rw [len] at found
  refine ⟨found,WhirCacheAgreement.extends_final step start q _ u,?_⟩
  intro j
  obtain ⟨i,sel,eq⟩ := WhirCacheAgreement.probe_prefix step start q pr deltaTag pre u
    (WhirGamma.completed_observed step start pr q done).1
  by_contra no
  apply out
  right
  apply Set.mem_iUnion.mpr
  refine ⟨j,Set.mem_iUnion.mpr ⟨i,?_⟩⟩
  simp only [bad,choose,Set.mem_ofPred_eq,sel,← eq,found]
  exact no

variable {g r : ℕ} (cfg : Config 15 2 13 106 g)

theorem same {p : Parent} {c : Commitments} {early late final : Cache}
    (domain : c.ctx = ctx) (j : Fin 4) (root : c.roots j = (roots ctx p).roots j)
    (left : All (roots ctx p) early final) (right : All c late final)
    (d : Data) (b : K) (m : Mask) :
    (table cfg (roots ctx p) early ⟨0,0⟩).words j =
      ((packet c late d b m).frame cfg).words j.castSucc := by
  funext i
  simp only [table,WhirEtaBase.Packet.frame,WhirEtaTransfer.grouped,packet,
    WhirMultiProof.rows,Fin.snoc_castSucc]
  refine (base_same left j _ _).trans (Eq.trans ?_ (base_same right j _ _).symm)
  unfold WhirBatchBridge.base
  rw [domain,root]
  rfl

structure Reader (r : ℕ) where
  plan : Fin r → Request
  record : Parent → Input → View r → Registration

/-- Positions and the number of candidate requests can depend on the prefix.
Only the recovered registration needs to stabilize. -/
structure Source where
  size : Input → ℕ
  plan : (pre : Input) → Fin (size pre) → Request
  record : Parent → (pre : Input) → View (size pre) → Registration

def Reader.source (rd : Reader r) : Source :=
  ⟨fun _ => r,fun _ => rd.plan,rd.record⟩

variable (rd : Source) (j : Fin 4) (limit : ℕ)

def recover (p : Parent) (pre : Input) (f : ℕ) (u : World) :=
  rd.record p pre (scan pr f pre (rd.plan pre) u).run.1

def inspect (f : ℕ) (pre : Input) (u : World) : Execution (Cache × Registration) := do
  let old ← WhirStoppedCache.inspect step start q (streamKey pr deltaTag pre) u
  let v ← scan pr f pre (rd.plan pre) u
  return (old,rd.record (lookup pr index old pre) pre v)

theorem certified (f : ℕ) (pre : Input) :
    Replayable (inspect step start q pr index rd f pre) := by
  apply bind_replay (WhirStoppedCache.inspect_replay step start q _)
  intro c
  exact bind_replay (scan_replay pr f pre _) (fun _ => pure_replay _)

theorem unseen (f : ℕ) (pre : Input) (u : World) :
    CausalStreamExposure.seen (inspect step start q pr index rd f pre u).run.2
      (streamKey pr deltaTag pre) = false := by
  simp only [inspect,ObservationReplay.run_bind,CanonicalTranscriptSampler.run_pure,List.append_nil]
  rw [show ∀ l r x, CausalStreamExposure.seen (l ++ r) x =
      (CausalStreamExposure.seen l x || CausalStreamExposure.seen r x) by
        intros; simp [CausalStreamExposure.seen],WhirStoppedCache.safe,scan_safe,Bool.false_or]

def event (pre : Input) (v : Cache × Registration) (z : K) :=
  let p := lookup pr index v.1 pre
  v.2.count ≤ limit ∧ bad v.2 j (table cfg (roots ctx p) v.1 ⟨0,0⟩) z

theorem capped {F : Type} [Fintype F] (n m l : ℕ) (test gate : F → Prop)
    [DecidablePred test] [DecidablePred gate] (eq : ∀ z, gate z ↔ m ≤ l ∧ test z)
    (small : (univ.filter test).card ≤ n * m) :
    (univ.filter gate).card ≤ n * l := by
  rw [show univ.filter gate = univ.filter (fun z => m ≤ l ∧ test z) from filter_congr (fun z _ => eq z)]
  by_cases h : m ≤ l
  · simpa only [h,true_and] using small.trans (Nat.mul_le_mul_left n h)
  · simp [h]

theorem count (pre : Input) (v : Cache × Registration) :
    (univ.filter (event pr ctx index cfg j limit pre v)).card ≤ 2^72 * limit := by
  let p := lookup pr index v.1 pre
  exact capped (2^72) v.2.count limit (bad v.2 j (table cfg (roots ctx p) v.1 ⟨0,0⟩))
    (event pr ctx index cfg j limit pre v) (fun _ => Iff.rfl) (small v.2 j (table cfg (roots ctx p) v.1 ⟨0,0⟩))

def Receipt (u : World) (c : Commitments) (a : Registration) :=
  ∃ (p : Parent) (pre post : Input) (recov : Registration),
    p.early.length = index ∧ Observed pr p u step start q ∧ (child pr p u).input <+: pre ∧
    WhirGamma.completed pr deltaTag pre post a.delta (shared u) (history step q start u).2 ∧
    (∃ N, ∀ f ≥ N, recover pr rd p pre f u = recov) ∧ a = atDelta recov a.delta ∧
    c.roots 0 = p.aux ∧ c.roots j = p.mult

theorem charge (nonzero : j ≠ 0) :
    ∃ exc : Set World, law exc ≤ rate q (2^72 * limit) ∧
      ∀ u ∉ exc, Bound step start q pr ctx index u →
      ∀ (c : Commitments) (a : Registration), c.ctx = ctx → a.count ≤ limit → Receipt step start q pr index rd j u c a →
      ∀ late, All c late (cache step start q u) →
      ∀ (d : Data) b (m : Mask) (e : Extraction ((packet c late d b m).frame cfg)),
        Balanced a j (e.base 0) (e.base j) → Separated a j (e.base 0) (e.base j) := by
  obtain ⟨exc,sz,clean⟩ := WhirGamma.trials step start pr q deltaTag
    (inspect step start q pr index rd) (certified step start q pr index rd)
    (unseen step start q pr index rd) (event pr ctx index cfg j limit) _ (count pr ctx index cfg j limit)
  refine ⟨exc,sz,?_⟩
  intro u out bound c a domain cap receipt late held d b m e bal
  obtain ⟨p,pre,post,v,len,obs,pref,done,ready,record,aux,mult⟩ := receipt
  obtain ⟨found,early⟩ := bound p len obs pre post a.delta pref done
  have hit := clean u out pre a.delta (WhirGamma.completed_observed step start pr q done)
    (oldAt step start q pr deltaTag pre u,v) (by
      obtain ⟨N,ok⟩ := ready
      refine ⟨N,fun f hf => ?_⟩
      simp only [inspect,ObservationReplay.run_bind,CanonicalTranscriptSampler.run_pure]
      change (_,rd.record (lookup pr index (oldAt step start q pr deltaTag pre u) pre) pre _) = _
      rw [found]
      exact Prod.ext rfl (ok f hf))
  simp only [event] at hit
  rw [found] at hit
  have ha : c.roots 0 = (roots ctx p).roots 0 := aux
  have hm : c.roots j = (roots ctx p).roots j := by simp only [roots,nonzero,ite_false,mult]
  apply WhirDeltaGroups.extract a j e rfl (same ctx cfg domain 0 ha early held d b m)
    (same ctx cfg domain j hm early held d b m) _ bal
  intro trap
  apply hit
  rw [record] at cap trap
  exact ⟨cap,trap⟩

end
end FormalProof4FHE.HasteBoots.WhirDeltaTransfer
