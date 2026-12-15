module
public import FormalProof4FHE.HasteBoots.WhirLiftCache

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirLiftFreeze
open WhirDeltaParent (Parent Observed child lookup cached child_header quoted decoded key read)
open WhirSharedMachine (shared history first seen exposed zero_log)
open WhirMerkleCache (cache cut_le exists_cut prefix_seen)
open WhirLiftCache (Groups Protected words protect size words_same)
open NativeRootMessage (Digest)
open InputIndexedOracle NativeTranscript MeasureTheory Finset OracleMachine ObservationReplay
open WhirJointQueries
open WhirRowSearch (streamKey)
open WhirSeedOrder (Ordered)
open WhirStoppedCache (before frozenCache)
open scoped Classical
noncomputable section

variable {S R : Type} (step : S → Command S R) (start : S) (q : ℕ)
    (pr : Digest) (tag : Input) (p : Parent) (u : World)

theorem touched (h : Log (S ⊕ R)) (x : Input) (hit : first step h = some x) :
    (OracleProgram.run (resume step 1 h.1) (shared u)).run.2.any (exposed x) = true := by
  rcases h with ⟨s|a,l⟩
  · cases e : step s <;> simp [first,CausalSeedExposure.request,e] at hit
    all_goals
      obtain ⟨h,rfl⟩ := hit
      simp only [resume,take.eq_2,e,OracleProgram.run,ObservationReplay.run_bind,
        ObservationReplay.read,ObservationReplay.hash,WriterT.run_mk,zero_log]
      simp_all [exposed,bytes]
  · simp [first,CausalSeedExposure.request] at hit

theorem observed (i : Fin q) (x : Input) (hit : first step (history step i start u) = some x) :
    seen step x q start u = true := by
  apply prefix_seen step start (show i.val + 1 ≤ q from i.isLt)
  unfold seen history
  rw [take_resume,OracleProgram.run_bind,ObservationReplay.run_bind,List.any_append]
  exact Bool.or_eq_true_iff.mpr (.inr (touched step u _ _ hit))

theorem bind_parent (ord : Ordered step start q (read pr) u)
    (obs : Observed pr p u step start q) {pre : Input}
    (pref : (child pr p u).input <+: pre)
    (hit : seen step (streamKey pr tag pre) q start u = true) :
    lookup pr p.early.length (WhirCacheAgreement.oldAt step start q pr tag pre u) (streamKey pr tag pre) = p := by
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
  have found := (ord x _ hit h).2
  change lookup pr p.early.length (frozenCache step start q x u) x = p
  rw [lookup,found,decoded]


variable {g r : ℕ} (groups : Parent → Groups g r) (index b k : ℕ)

def cost (q g b : ℕ) := WhirSeedOrder.risk q + WhirSeedOrder.risk q +
  (g : ENNReal) * ((q : ENNReal) * ((q : ENNReal) * ((max q (2^(b+1)) : ℕ) / (2 : ENNReal)^512)))

def Frozen (w : World) :=
  ∀ p : Parent, p.early.length = index → Observed pr p w step start q →
  ∀ tag pre : Input, (child pr p w).input <+: pre →
    words (groups p) b k (WhirCacheAgreement.oldAt step start q pr tag pre w) =
      words (groups p) b k (cache step start q w)

theorem freeze :
    ∃ exc : Set World, law exc ≤ cost q g b ∧
      ∀ w ∉ exc, Frozen step start q pr groups index b k w := by
  let choose := fun h old => groups (lookup pr index old ((first step h).getD []))
  let bad (j : Fin g) (i : Fin q) := {w |
    let old := cache step start i w
    let c := choose (history step i start w) old
    ¬ Protected (c.group j) b old (cache step start q w)}
  have each (j : Fin g) : law (⋃ i, bad j i) ≤
      (q : ENNReal) * ((q : ENNReal) * ((max q (2^(b+1)) : ℕ) / (2 : ENNReal)^512)) := by
    refine (measure_iUnion_fintype_le law _).trans ?_
    have one (i : Fin q) : law (bad j i) ≤
        (q : ENNReal) * ((max q (2^(b+1)) : ℕ) / (2 : ENNReal)^512) := by
      refine (measure_mono ?_).trans ((WhirMerkleCache.bound step start i
        (fun h old => protect ((choose h old).group j) b old)
        q (max q (2^(b+1))) i.isLt.le
        (fun _ => (size _ _ _).trans (le_max_right _ _))).trans ?_)
      · intro w h
        by_contra no
        exact h ⟨fun c => no (.inl c),fun c => no (.inr c)⟩
      rw [max_eq_right (i.isLt.le.trans (le_max_left q (2^(b+1))))]
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
      sum_le_sum (s := univ) (fun i _ => one i)
  obtain ⟨e,sz,ord⟩ := WhirSeedOrder.order step start q (WhirDeltaParent.read pr)
  refine ⟨e ∪ ⋃ j, ⋃ i, bad j i,(measure_union_le _ _).trans
    (add_le_add sz ((measure_iUnion_fintype_le law _).trans ?_)),?_⟩
  · simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
      sum_le_sum (s := univ) (fun j _ => each j)
  intro u out p len obs tag pre pref
  let x := streamKey pr tag pre
  let i := before step start q x u
  change words (groups p) b k (cache step start i u) = _
  have le : i ≤ q := cut_le step start _ q u
  rcases le.eq_or_lt with eq|lt
  · rw [eq]
  have atCut (stop : ℕ → ((S ⊕ R) × List Observation) → Prop)
      (lt : WhirMerkleCache.cut step start stop q u < q) :
      stop (WhirMerkleCache.cut step start stop q u) (history step (WhirMerkleCache.cut step start stop q u) start u) :=
    (Nat.find_spec (exists_cut step start stop q u)).resolve_left lt.ne
  have sel : first step (history step i start u) = some x :=
    atCut (fun _ h => first step h = some x) lt
  have found := bind_parent step start q pr tag p u (ord u (fun h => out (.inl h))) obs pref
    (observed step start q u ⟨i,lt⟩ x sel)
  rw [len] at found
  change lookup pr index (cache step start i u) x = p at found
  apply words_same _ (WhirCacheAgreement.extends_final step start q x u)
  intro j
  by_contra no
  apply out
  right
  refine Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨⟨i,lt⟩,?_⟩⟩
  simp only [bad,choose,Set.mem_ofPred_eq,sel,Option.getD_some,found]
  exact no

open WhirJointSource (Placement Layout Fits book up physical Values)
open WhirGkrBooks (Schema Located Conclusion schema)
open WhirJointList (Bundle Agrees Domain)
open WhirGkrTree (Identity)
open WhirLiftPhysical (tables folded)
open WhirPulled (clear)
open WhirLiftSource (Rep entry)
variable {s : WhirLookupRegistration.Setup} {n m h t : ℕ}

structure Source (s : WhirLookupRegistration.Setup) (g r h t b k : ℕ) where
  code : Domain b k (2^h + t)
  desc : Parent → Schema s
  layout : Parent → Layout s r h
  groups : Parent → Groups g r

variable {step start q pr index b k} (src : Source s g r h t b k)
    {w : World} {comm : WhirCacheAgreement.Commitments} {c : WhirGkrLayout.Chain s n m}
    {d : WhirGkrTerminal.Data s} {z : WhirLiftSource.Lift c d} {a aux : WhirOtp.Memory}

def Source.list := book src.code src.desc src.layout (fun p => words (src.groups p) b k)

def Result (pr : Digest) (step : S → Command S R) (start : S) (budget index : ℕ) (w : World)
    (comm : WhirCacheAgreement.Commitments) (c : WhirGkrLayout.Chain s n m)
    (d : WhirGkrTerminal.Data s) (z : WhirLiftSource.Lift c d) (a aux : WhirOtp.Memory) :=
    ∃ p first post, Located pr step start budget index w comm c p first post ∧
      ∀ pos : Placement c d z r h, ∀ (v : Values r) (tail : Bundle r),
      src.desc p = schema d → Fits c d z pos (src.layout p) →
      (∀ i, (tail i).natDegree < t ∨ tail i = 0) →
      Agrees src.code (words (src.groups p) b k (cache step start budget w)) (up v) tail →
      ¬ Identity c d (tables c d z (physical c d z pos v)) a aux →
      ∃ i : Rep d, ∃ j : Fin (z.count i), ∃ lane,
        folded c d z (physical c d z pos v) i j lane ≠ clear (entry (z.rows i) j) a lane

theorem reduce (held : Frozen step start q pr src.groups index b k w)
    (result : Conclusion pr src.list step start q index w comm c d z a aux) :
    Result src pr step start q index w comm c d z a aux := by
  obtain ⟨p,fst,post,loc,good⟩ := WhirJointSource.reduce c d z src.code src.desc src.layout
    (fun p => words (src.groups p) b k) result
  refine ⟨p,fst,post,loc,?_⟩
  intro pos v tail hs hl
  apply good pos v tail hs hl
  intro tag _ xs lo _
  obtain ⟨fuel,_,hd⟩ := loc.2.2.2.tables
  exact held p loc.1 loc.2.2.1 tag xs
    ((WhirLookupRetry.decoded pr fuel hd).1.trans ((List.prefix_append _ _).trans lo))

end
noncomputable section

open WhirLookupRegistration (Setup)
variable {br ks : Setup} {n m k gl gr rl rr h t b f : ℕ}
open WhirLiftTerminal (Stage jobs Sound)

open InputIndexedOracle NativeTranscript
open WhirTerminalMachine (Logged design Seen)
open WhirGkrLink (Checked)
open WhirGkrCircuit (registered Verified)
open WhirGkrTerminal (Valid)
open WhirLookupRegistration (Prelude)
open NativeRootMessage (Digest)
open WhirSharedMachine (history)
open WhirForkExecution (Check)
open WhirMultiplicity (prepare publicData circuit)
open WhirForkVerifier (Machine Wire Output pipeline stage inst)
open WhirGateLayout (terminal)
open WhirGateCubic (Correct)
open WhirGateLoop (result)
open WhirSharedSumcheck (etaTag)
open WhirSharedPath (pack)
open WhirCacheAgreement (oldAt)
open WhirEtaBase (Extraction cross)
open WhirDeltaGroups (Separated)

variable {index g : ℕ} (pr : Digest) (fuel attempts : ℕ) (mode : Prelude br ks index k)
    (stages : WhirAuxFork.Parent → Stage br ks n m k)
variable (ctx : Digest)
variable [NeZero k] (q : ℕ) (after : WhirAuxFork.Parent → Wire k → Output k → Check Unit)
theorem machine (left : Source br gl rl h t b f) (right : Source ks gr rr h t b f)
    (link : Logged pr fuel attempts mode (jobs stages))
    (markers : Fin 8 → WhirAuthenticatedChain.Slot (Machine k) (Option (WhirForkVerifier.Result k)))
    (cfg : WhirFinalPath.Setup (Machine k) (Option (WhirForkVerifier.Result k)) q g) (hq : q ≤ 2^128) :
    ∃ exc : Set World, law exc ≤ WhirGateTransfer.budget q n + WhirCacheAgreement.risk q +
        (q : ENNReal) * (1 / 2^174) +
        WhirGkrBooks.risk q (LiftWhirAndGkr.bjListSize b f) (LiftWhirAndGkr.bjListSize b f) +
        (cost q gl b + cost q gr b) ∧
      ∀ w ∉ exc, ∀ (a : WhirAuxFork.Parent) (p : Wire k) (o : Output k),
        let pub := publicData ctx (registered (design (jobs stages)))
        let program := pipeline pr pub (prepare (registered (design (jobs stages))) (WhirLookupRegistration.before pr fuel attempts br ks mode)) fuel after
        let machineStep := @OracleProgramMachine.step (Option (WhirForkVerifier.Result k))
        (history machineStep q program w).1 = .inr (some (a,p,o)) →
        let old := oldAt machineStep program q pr etaTag o.preEta w
        let d := stage pub a p o.batch o.lin o.fold
        let i := inst pub a p d o.beta
        let c := circuit (registered (design (jobs stages)) a)
        let aux := WhirFinalPath.Setup.build q cfg
        let P := pack i old d o.beta
        WhirForkPath.Evidence machineStep program q markers w aux i old d o.beta o.eta →
        Seen pr fuel w (history machineStep q program w).2 (jobs stages a) ∧
        Checked pr fuel attempts w (history machineStep q program w).2 (design (jobs stages) a).left ∧
        Checked pr fuel attempts w (history machineStep q program w).2 (design (jobs stages) a).right ∧
        (∀ j, WhirMultiProof.metadata i.commitments.ctx old (i.commitments.roots j) = p.groups j) ∧
        ∃ e : Extraction (P.frame aux.first.toConfig),
          (cross e P.weights P.sent).actual = P.sent ∧
          ((terminal c (result o.batch)).bind (e.base 0) (e.base 3)).Consistent ∧
          (∀ j, (c.equations j).value (e.base 0) (e.base 3) = 0) ∧
          Correct c (e.base 0) (e.base 3) ∧
          Separated (registered (design (jobs stages)) a).br 1 (e.base 0) (e.base 1) ∧
          Separated (registered (design (jobs stages)) a).ks 2 (e.base 0) (e.base 2) ∧
          Verified (design (jobs stages) a) (e.base 0) (e.base 1) (e.base 2) ∧
          Valid (design (jobs stages) a).left (jobs stages a).layout.left.data (e.base 0) ∧
          Valid (design (jobs stages) a).right (jobs stages a).layout.right.data (e.base 0) ∧
          Sound (stages a) (e.base 0) ∧
          Result left pr machineStep program q index w i.commitments _ _
            (stages a).left (e.base 0) (e.base 1) ∧
          Result right pr machineStep program q index w i.commitments _ _
            (stages a).right (e.base 0) (e.base 2) := by
  let pub := publicData ctx (registered (design (jobs stages)))
  let init := WhirLookupRegistration.before pr fuel attempts br ks mode
  let program := pipeline pr pub (prepare (registered (design (jobs stages))) init) fuel after
  let st := @OracleProgramMachine.step (Option (WhirForkVerifier.Result k))
  obtain ⟨exc,sz,good⟩ := WhirGkrBooks.machine pr fuel attempts mode stages ctx q after
    left.list right.list link markers cfg hq
  obtain ⟨x,sx,hx⟩ := freeze st program q pr left.groups index b f
  obtain ⟨y,sy,hy⟩ := freeze st program q pr right.groups index b f
  refine ⟨exc ∪ (x ∪ y),(measure_union_le _ _).trans
    (add_le_add sz ((measure_union_le _ _).trans (add_le_add sx sy))),?_⟩
  intro u out par p o pubData prog step done old data i circ aux P run
  obtain ⟨seen,lck,rck,metadata,e,cross',term,zero,ok,bl,kl,verified,lv,rv,sound,br',ks'⟩ :=
    good u (fun h => out (.inl h)) par p o done run
  exact ⟨seen,lck,rck,metadata,e,cross',term,zero,ok,bl,kl,verified,lv,rv,sound,
    reduce left (hx u (fun h => out (.inr (.inl h)))) br',
    reduce right (hy u (fun h => out (.inr (.inr h)))) ks'⟩

def mainDomain (w : WhirGoldFour.K) (half : w^(2^19) = -1) :
    WhirJointList.Domain 19 1 (2^18 + 228) :=
  let d := WhirJointList.main w half
  ⟨d.agr,d.cert,d.limit,d.small,d.pos,d.xs,d.distinct⟩

theorem threshold (w : WhirGoldFour.K) (half : w^(2^19) = -1) :
    (mainDomain w half).cert.A = 498073 := rfl

theorem group_bound (q g : ℕ) (hg : g ≤ 2^64) (le : q ≤ 2^128) :
    cost q g 19 ≤ (q : ENNReal) * (1 / 2^254) + q * (1 / 2^254) + q * (1 / 2^192) := by
  unfold cost
  refine add_le_add (show WhirSeedOrder.risk q + WhirSeedOrder.risk q ≤ _ from
    le_trans (le_self_add : WhirSeedOrder.risk q + WhirSeedOrder.risk q ≤ WhirForkCache.budget q)
      (WhirForkCache.numeric q le)) ?_
  have groups : (g : ENNReal) ≤ 2^64 := by exact_mod_cast hg
  have hm : max q (2^20) ≤ 2^128 := max_le le (by decide +kernel)
  have hd : ((max q (2^20) : ℕ) : ENNReal) ≤ 2^128 := by exact_mod_cast hm
  have he : (q : ENNReal) ≤ 2^128 := by exact_mod_cast le
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ bot_le
  refine (mul_le_mul groups (mul_le_mul he (ENNReal.div_le_div_right hd _) bot_le bot_le) bot_le bot_le).trans ?_
  apply le_of_eq
  rw [← mul_div_assoc,← mul_div_assoc,ENNReal.div_eq_div_iff (by positivity) (by finiteness)
    (by positivity) (by finiteness)]
  rw [← pow_add,← pow_add,← pow_add,mul_one]


theorem numeric (q gl gr : ℕ) (hq : q ≤ 2^128) (hl : gl ≤ 2^64) (hr : gr ≤ 2^64) :
    WhirGkrBooks.risk q (LiftWhirAndGkr.bjListSize 19 1) (LiftWhirAndGkr.bjListSize 19 1) +
      (cost q gl 19 + cost q gr 19) ≤ (q : ENNReal) * (1 / 2^171) := by
  have cache := WhirForkCache.numeric q hq
  rw [WhirGkrBooks.risk,WhirGkrBooks.combined,WhirGkrBooks.freezeRisk]
  refine (add_le_add (add_le_add (add_le_add (add_le_add cache (add_le_add cache cache)) cache)
    le_rfl) (add_le_add (group_bound q gl hl hq) (group_bound q gr hr hq))).trans ?_
  simp only [← mul_add]
  apply mul_le_mul_of_nonneg_left _ bot_le
  have nz : (WhirParameters.goldExt4Size : ENNReal) ≠ 0 := by exact_mod_cast (by decide +kernel : WhirParameters.goldExt4Size ≠ 0)
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add,ENNReal.toReal_div,ENNReal.toReal_pow,
    ENNReal.toReal_one,ENNReal.toReal_ofNat,ENNReal.toReal_natCast]
  norm_num [LiftWhirAndGkr.bjListSize,WhirParameters.goldExt4Size,WhirParameters.goldilocksPrime]

end
end FormalProof4FHE.HasteBoots.WhirLiftFreeze
