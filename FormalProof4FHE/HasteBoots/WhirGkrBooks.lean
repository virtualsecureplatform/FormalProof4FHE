module
public import FormalProof4FHE.HasteBoots.WhirGkrTape

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirGkrBooks
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirGoldFour (K)
open WhirLookupRegistration (Setup Draws)
open WhirLookupLayout (slots)
open WhirGkrExecution (muTag alphaTag rhoTag)
open WhirGkrSchedule (muAt beginAt rhoAt address Round At)
open WhirGkrLayout (Chain Index)
open WhirDeltaParent (Parent child Observed)
open WhirMultiProof (Cache)
open WhirGkrMemory (Source Matches Bound reader)
open WhirGkrTrials (Test muTest alphaTest rhoTest)
open WhirGkrRewind (Level Clean)
open WhirGkrTree (leaf)
open WhirGkrTerminal (Data)
open WhirLiftSource (Tables)
open WhirOtp (Memory)
open WhirGkrTape (head Path Prefix initial base build width plan)
open WhirPriorScalars (View)
open WhirCacheAgreement (Commitments All oldAt)
open WhirSharedMachine (history shared)
open WhirOodBinding (Config)
open WhirEtaBase (Extraction)
open scoped Classical
noncomputable section

variable {s : Setup} {n m b g D : ℕ}
abbrev Book (s : Setup) (b : ℕ) :=
  Parent → Cache → Draws s → Fin b → Level s (s.layers+1)

def empty (d : ℕ) : Test d := ⟨fun _ => False,by simp⟩

/-- Selection uses the transcript length. There is no guess of the layer or round. -/
def pick {I : Type} (pos : I → ℕ) (xs : Input) (make : I → Test D) :=
  Function.extend pos make (fun _ => empty D) xs.length

theorem picked {I : Type} {pos : I → ℕ} (inj : Function.Injective pos)
    {xs : Input} {i : I} (eq : xs.length = pos i) (make : I → Test D) :
    pick pos xs make = make i := by
  rw [pick,eq,inj.extend_apply]

variable (pr : Digest) (seed : Chain s n m) (book : Book s b)

abbrev Selector (s : Setup) (n m D : ℕ) :=
  ℕ → Input → Chain s n m → Memory → Level s (s.layers+1) → Test D

def mu : Selector s n m 1 := fun l xs c a t =>
  pick (fun i : Fin (s.layers+1) => muAt pr s l i.val) xs
    (fun i => muTest c a t i.val (Nat.le_of_lt_succ i.isLt))

def alpha : Selector s n m 1638 := fun l xs c a t =>
  if h : slots s.keys * 2 ≤ 1638 then
    pick (fun j : Index s => beginAt pr s l j.val) xs (alphaTest c a t h)
  else empty 1638

def rho : Selector s n m 3 := fun l xs c a t =>
  pick (address (s := s) pr l) xs (fun i => rhoTest c a t i.1 i.2)

def source (sel : Selector s n m D) : Source b D :=
  ⟨width,plan,fun p old xs v i a =>
    let c := build pr p seed xs v
    sel (base pr p s xs v) xs c a (book p old c.stage.draws i)⟩

variable {S R : Type} (step : S → OracleMachine.Command S R) (start : S) (q : ℕ)
    (ctx : Digest) (index : ℕ) (cfg : Config 15 2 13 106 g)

def readers : WhirGkrTrials.Plan pr (b * 2^36) 1638 where
  mu := reader step start q pr muTag ctx index cfg (source pr seed book (mu pr))
  alpha := reader step start q pr alphaTag ctx index cfg (source pr seed book (alpha pr))
  rho := reader step start q pr rhoTag ctx index cfg (source pr seed book (rho pr))

variable (p : Parent) (w : World) (c : Chain s n m) (first post : Input)
    (d : Data s) (t : Tables d)

/-- The remaining list obligation refers only to the unmasked leaf pair,
at the table draws decoded from the actual branch. -/
def Present :=
  ∀ tag ∈ [muTag,alphaTag,rhoTag], ∀ xs : Input, head c first <+: xs → xs <+: post →
    ∃ i, book p (oldAt step start q pr tag xs w) c.stage.draws i = leaf c d t

variable {pr seed book step start q p w c first post d t}
variable (path : Path pr w p c first (history step q start w).2 post)
    (cover : Present pr book step start q p w c first post d t)

include path cover in
theorem recover (seed : Chain s n m) (a : Memory) {tag : Input}
    (mem : tag ∈ [muTag,alphaTag,rhoTag]) (sel : Selector s n m D)
    {xs : Input} (lo : head c first <+: xs) (hi : xs <+: post)
    (target : Test D)
    (same : ∀ v : View (width xs), Prefix pr w p c first (history step q start w).2 post xs v →
      sel (head c first).length xs (build pr p seed xs v) a (leaf (build pr p seed xs v) d t) = target) :
    Matches step start q pr tag p w (source pr seed book sel) xs a target := by
  obtain ⟨i,hi'⟩ := cover tag mem xs lo hi
  obtain ⟨v,N,hN⟩ := WhirGkrMemory.view pr w xs (plan xs)
  have valid : Prefix pr w p c first (history step q start w).2 post xs v :=
    ⟨path,lo,hi,N,hN⟩
  have eq : (build pr p seed xs v).stage.draws = c.stage.draws :=
    congrArg Prod.snd (WhirGkrTape.origin valid)
  refine ⟨N,fun f hf => ⟨i,?_⟩⟩
  simp only [source,hN f hf,WhirGkrTape.length valid,eq,hi']
  have get := same v valid
  rw [WhirGkrTape.leaves valid seed d t] at get
  exact get


variable (seed : Chain s n m) {ctx index cfg}
    {comm : Commitments} {late : Cache} {data : WhirBatchBridge.Data} {beta : K} {mask : WhirBatchBridge.Mask}
    (e : Extraction ((WhirBatchBridge.packet comm late data beta mask).frame cfg))
    (len : p.early.length = index) (obs : Observed pr p w step start q)
    (domain : comm.ctx = ctx) (root : comm.roots 0 = p.aux)
    (held : All comm late (WhirMerkleCache.cache step start q w))

include path cover len obs domain root held in
theorem avoid {tag : Input} (mem : tag ∈ [muTag,alphaTag,rhoTag]) (sel : Selector s n m D)
    (bound : Bound step start q pr tag ctx index w)
    (safe : WhirGkrTrials.Safe step start pr q
      (reader step start q pr tag ctx index cfg (source pr seed book sel)) w)
    {pos : ℕ} {x : K} (atX : At pr w (history step q start w).2 (head c first) post tag pos x)
    (target : Test D)
    (same : ∀ (xs : Input) (v : View (width xs)),
      Prefix pr w p c first (history step q start w).2 post xs v → xs.length = pos →
      sel (head c first).length xs (build pr p seed xs v) (e.base 0) (leaf (build pr p seed xs v) d t) = target) :
    ¬ target.bad x := by
  obtain ⟨xs,ys,lo,hi,size,done⟩ := atX
  have sub := (WhirGateLoop.receipt done).2.trans hi
  have found := recover path cover seed (e.base 0) mem sel lo sub target (fun v h => same xs v h size)
  obtain ⟨fuel,_,hd⟩ := path.tables
  have pref : (child pr p w).input <+: xs :=
    (WhirLookupRetry.decoded pr fuel hd).1.trans ((List.prefix_append _ _).trans lo)
  have get := WhirGkrMemory.listed step start q pr tag p w ctx index cfg _ bound len obs pref
    done domain root held e found
  exact safe xs ys x done _ (WhirGkrTrials.listed _ _ _ _ _ get)

def Frozen (step : S → OracleMachine.Command S R) (start : S) (q : ℕ) (pr ctx : Digest)
    (index : ℕ) (w : World) :=
  Bound step start q pr muTag ctx index w ∧ Bound step start q pr alphaTag ctx index w ∧
    Bound step start q pr rhoTag ctx index w

include path cover len obs domain root held in
theorem clean (cap : slots s.keys * 2 ≤ 1638)
    (frozen : Frozen step start q pr ctx index w)
    (safe : WhirGkrTrials.Protected step start pr q
      (readers pr seed book step start q ctx index cfg) w) :
    Clean c (e.base 0) (leaf c d t) := by
  constructor
  · intro k h
    have done : At pr w (history step q start w).2 (head c first) post muTag
        (muAt pr s (head c first).length k) (WhirGkrTerminal.coordinates c k h 0) := by
      cases k with
      | zero => exact path.time.first
      | succ k => exact path.time.mu ⟨k,h⟩
    apply avoid path cover seed e len obs domain root held (by simp) (mu pr)
      frozen.1 safe.1 done (muTest c (e.base 0) (leaf c d t) k h)
    intro xs v pref eq
    let loc : Fin (s.layers+1) → ℕ := fun i => muAt pr s (head c first).length i.val
    have inj : Function.Injective loc := (WhirGkrSchedule.folds pr _ _).injective.comp Fin.val_injective
    unfold mu
    rw [picked inj (i := ⟨k,Nat.lt_succ_of_le h⟩) eq]
    exact WhirGkrTape.mu pref seed _ d t k h eq.ge
  · intro j
    apply avoid path cover seed e len obs domain root held (by simp) (alpha pr)
      frozen.2.1 safe.2.1 (path.time.alpha j) (alphaTest c (e.base 0) (leaf c d t) cap j)
    intro xs v pref eq
    let loc : Index s → ℕ := fun i => beginAt pr s (head c first).length i.val
    have inj : Function.Injective loc := (WhirGkrSchedule.batches pr _ _).injective.comp Fin.val_injective
    rw [alpha,dite_eq_left cap,picked inj (i := j) eq]
    exact WhirGkrTape.alpha pref seed _ d t j cap eq.ge
  · intro j i
    apply avoid path cover seed e len obs domain root held (by simp) (rho pr)
      frozen.2.2 safe.2.2 (path.time.rho j i) (rhoTest c (e.base 0) (leaf c d t) j i)
    intro xs v pref eq
    rw [rho,picked (WhirGkrSchedule.unique (s := s) pr (head c first).length) (i := ⟨j,i⟩) eq]
    exact WhirGkrTape.rho pref seed _ d t j i eq.ge


open WhirLiftSource (Lift Rep entry)
open WhirLiftPhysical (Physical tables folded)
open WhirGkrTree (Reduction Identity)
open MeasureTheory

def freezeRisk (q : ℕ) := WhirForkCache.budget q +
  (WhirForkCache.budget q + WhirForkCache.budget q)

theorem freeze (step : S → OracleMachine.Command S R) (start : S) (q : ℕ)
    (pr ctx : Digest) (index : ℕ) :
    ∃ exc : Set World, law exc ≤ freezeRisk q ∧ ∀ u ∉ exc, Frozen step start q pr ctx index u := by
  obtain ⟨x,sx,hx⟩ := WhirGkrMemory.protect step start q pr muTag ctx index
  obtain ⟨y,sy,hy⟩ := WhirGkrMemory.protect step start q pr alphaTag ctx index
  obtain ⟨z,sz,hz⟩ := WhirGkrMemory.protect step start q pr rhoTag ctx index
  refine ⟨x ∪ (y ∪ z),(measure_union_le _ _).trans
    (add_le_add sx ((measure_union_le _ _).trans (add_le_add sy sz))),?_⟩
  intro u out
  exact ⟨hx u (fun h => out (.inl h)),hy u (fun h => out (.inr (.inl h))),
    hz u (fun h => out (.inr (.inr h)))⟩

def Located (pr : Digest) (step : S → OracleMachine.Command S R) (start : S) (q index : ℕ)
    (w : World) (comm : Commitments) (c : Chain s n m) (p : Parent) (first post : Input) :=
  p.early.length = index ∧ comm.roots 0 = p.aux ∧ Observed pr p w step start q ∧
  Path pr w p c first (history step q start w).2 post

def Conclusion (pr : Digest) (book : Book s b) (step : S → OracleMachine.Command S R) (start : S)
    (q index : ℕ) (w : World) (comm : Commitments) (c : Chain s n m) (d : Data s)
    (z : Lift c d) (a aux : Memory) :=
  ∃ p first post, Located pr step start q index w comm c p first post ∧
    ∀ v : Physical c d z, Present pr book step start q p w c first post d (tables c d z v) →
      ¬ Identity c d (tables c d z v) a aux →
      ∃ i : Rep d, ∃ j : Fin (z.count i), ∃ lane,
        folded c d z v i j lane ≠ WhirPulled.clear (entry (z.rows i) j) a lane

include domain held in
theorem reduce (z : Lift c d) (aux : Memory)
    (cap : slots s.keys * 2 ≤ 1638)
    (frozen : Frozen step start q pr ctx index w)
    (safe : WhirGkrTrials.Protected step start pr q
      (readers pr seed book step start q ctx index cfg) w)
    (located : ∃ p first post, Located pr step start q index w comm c p first post)
    (reduction : Reduction c d (e.base 0) z aux) :
    Conclusion pr book step start q index w comm c d z (e.base 0) aux := by
  obtain ⟨par,u,v,h⟩ := located
  refine ⟨par,u,v,h,?_⟩
  intro t covered bad
  have ok := clean h.2.2.2 covered seed e h.1 h.2.2.1 domain h.2.1 held cap frozen safe
  exact (reduction t bad).resolve_left (not_not.mpr ok)

end
noncomputable section
open WhirLookupRegistration (Setup Branch branch parent verify before Prelude)
open WhirForkExecution (Passed returned)
open WhirTerminalMachine (Logged design)
open WhirGkrCircuit (registered)
open WhirMultiplicity (prepare)
open WhirForkVerifier (Wire)
open WhirLiftTerminal (Stage jobs)

variable {S R : Type} (step : S → OracleMachine.Command S R) (start : S) (q : ℕ)
    (pr ctx : Digest) (fuel attempts : ℕ)
    {index n m k : ℕ} {s br ks : Setup}

theorem located {w : World} {b : Branch s} {x : WhirDeltaExecution.Built}
    {c : Chain s n m} {comm : Commitments}
    (len : b.parent.early.length = index) (root : comm.roots 0 = b.parent.aux)
    (data : WhirGkrLink.Wired pr fuel attempts w (history step q start w).2 b x c)
    (ok : Passed w (history step q start w).2 (verify s pr fuel attempts b) x) :
    ∃ p first post, Located pr step start q index w comm c p first post := by
  obtain ⟨_,_,sess,trace⟩ := WhirGkrLink.linked pr fuel attempts data ok
  obtain ⟨first,mid,_,_,hd,hl,_⟩ := trace.2.2
  obtain ⟨_,ht,_⟩ := WhirForkExecution.split ok
  simp only [Passed,WhirDeltaExecution.beginChild,OracleProgram.run_bind,ObservationReplay.run_bind,
    OracleProgram.run,CanonicalTranscriptSampler.run_pure,List.append_nil] at ht
  exact ⟨b.parent,first,mid,len,root,ht.2,⟨fuel,attempts,hd⟩,
    WhirGkrSchedule.timeline pr fuel sess.wire c hl⟩

variable (mode : Prelude br ks index k) (stages : WhirAuxFork.Parent → Stage br ks n m k)

theorem both {w : World} {a : WhirAuxFork.Parent} {p : Wire k}
    (conn : Logged pr fuel attempts mode (jobs stages))
    (ok : Passed w (history step q start w).2
      (prepare (registered (design (jobs stages))) (before pr fuel attempts br ks mode)) (a,p)) :
    (∃ par first post, Located pr step start q index w (WhirForkCache.commits ctx a)
      (design (jobs stages) a).left par first post) ∧
    (∃ par first post, Located pr step start q index w (WhirForkCache.commits ctx a)
      (design (jobs stages) a).right par first post) := by
  obtain ⟨⟨pa,body⟩,h,last⟩ := WhirForkExecution.split ok
  have eq := (Prod.mk.inj (returned last)).1
  subst pa
  obtain ⟨allowed,h⟩ := WhirLookupRegistration.released pr fuel attempts br ks mode h
  obtain ⟨⟨initial,l⟩,hi,h⟩ := WhirForkExecution.split h
  obtain ⟨x,hx,h⟩ := WhirForkExecution.split h
  obtain ⟨r,hr,h⟩ := WhirForkExecution.split h
  obtain ⟨y,hy,h⟩ := WhirForkExecution.split h
  obtain ⟨o,ho,h⟩ := WhirForkExecution.split h
  rw [← (Prod.mk.inj (returned h)).1]
  obtain ⟨left,right⟩ := WhirTerminalMachine.logged_connected pr fuel attempts mode (jobs stages) conn
    _ allowed _ _ _ _ _ _ _ hi hx hr hy ho
  exact ⟨located step start q pr fuel attempts initial.atIndex rfl left hx,
    located step start q pr fuel attempts initial.atIndex rfl right hy⟩

end
noncomputable section
variable {n m k l r : ℕ}
open MeasureTheory

def risk (q l r : ℕ) :=
  (freezeRisk q + WhirForkCache.budget q) +
    (WhirGkrTrials.risk q (l * 2^36) 1638 + WhirGkrTrials.risk q (r * 2^36) 1638)

variable {br ks : Setup}
open WhirLiftTerminal (Stage jobs Sound)

open InputIndexedOracle NativeTranscript
open WhirTerminalMachine (Logged design Seen)
open WhirGkrLink (Checked)
open WhirGkrCircuit (registered Verified)
open WhirGkrTerminal (Valid)
open WhirLookupRegistration (Prelude before)
open NativeRootMessage (Digest)
open WhirSharedMachine (history)
open WhirForkExecution (Check)
open WhirMultiplicity (prepare publicData circuit)
open WhirForkVerifier (Machine Result Wire Output pipeline stage inst)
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
theorem machine (leftBook : Book br l) (rightBook : Book ks r)
    (link : Logged pr fuel attempts mode (jobs stages))
    (markers : Fin 8 → WhirAuthenticatedChain.Slot (Machine k) (Option (Result k)))
    (cfg : WhirFinalPath.Setup (Machine k) (Option (Result k)) q g) (hq : q ≤ 2^128) :
    ∃ exc : Set World, law exc ≤ WhirGateTransfer.budget q n + WhirCacheAgreement.risk q +
        (q : ENNReal) * (1 / 2^174) + risk q l r ∧
      ∀ w ∉ exc, ∀ (a : WhirAuxFork.Parent) (p : Wire k) (o : Output k),
        let pub := publicData ctx (registered (design (jobs stages)))
        let program := pipeline pr pub (prepare (registered (design (jobs stages))) (before pr fuel attempts br ks mode)) fuel after
        let machineStep := @OracleProgramMachine.step (Option (Result k))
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
          Conclusion pr leftBook machineStep program q index w i.commitments _ _
            (stages a).left (e.base 0) (e.base 1) ∧
          Conclusion pr rightBook machineStep program q index w i.commitments _ _
            (stages a).right (e.base 0) (e.base 2) := by
  let pub := publicData ctx (registered (design (jobs stages)))
  let init := before pr fuel attempts br ks mode
  let program := pipeline pr pub (prepare (registered (design (jobs stages))) init) fuel after
  let st := @OracleProgramMachine.step (Option (Result k))
  let seed := design (jobs stages) WhirForkCache.fallback
  let config := (WhirFinalPath.Setup.build q cfg).first.toConfig
  obtain ⟨exc,size,good⟩ := WhirGkrTree.machine pr fuel attempts mode stages ctx q after link markers cfg hq
  obtain ⟨f,sf,hf⟩ := freeze st program q pr ctx index
  obtain ⟨x,sx,hx⟩ := WhirForkCache.sound pr ctx st program q
  obtain ⟨y,sy,hy⟩ := WhirGkrTrials.protect st program pr q
    (readers pr seed.left leftBook st program q ctx index config)
  obtain ⟨z,sz,hz⟩ := WhirGkrTrials.protect st program pr q
    (readers pr seed.right rightBook st program q ctx index config)
  refine ⟨exc ∪ ((f ∪ x) ∪ (y ∪ z)),(measure_union_le _ _).trans (add_le_add size
    ((measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans (add_le_add sf sx))
      ((measure_union_le _ _).trans (add_le_add sy sz))))),?_⟩
  intro u out par p o pubData prog step done old data i circ aux P run
  obtain ⟨seen,lck,rck,metadata,e,cross',term,zero,ok,left,right,verified,bl,kl,sound,br',ks'⟩ :=
    good u (fun h => out (.inl h)) par p o done run
  have frozen := hf u (fun h => out (.inr (.inl (.inl h))))
  have held := WhirLookupGroups.held ctx (registered (design (jobs stages))) init pr q fuel after
    u par p o (hx u (fun h => out (.inr (.inl (.inr h))))) done
  have prefixOk := (WhirForkVerifier.segment pr pub q
    (prepare (registered (design (jobs stages))) init) fuel after u par p o done).1
  obtain ⟨lpath,rpath⟩ := both st program q pr ctx fuel attempts mode stages link prefixOk
  have cap := WhirGkrTrials.limit (WhirGkrCircuit.design seed)
  let mask := WhirAuxMask.frozenMask old p.root (WhirMultiProof.extValue p.mask)
  refine ⟨seen,lck,rck,metadata,e,cross',term,zero,ok,left,right,verified,bl,kl,sound,?_,?_⟩
  · exact reduce (data := data) (beta := o.beta) (mask := mask) (cfg := config)
      seed.left e rfl held (stages par).left _ ((Nat.le_add_right _ _).trans cap)
      frozen (hy u (fun h => out (.inr (.inr (.inl h))))) lpath br'
  · exact reduce (data := data) (beta := o.beta) (mask := mask) (cfg := config)
      seed.right e rfl held (stages par).right _ ((Nat.le_add_left _ _).trans cap)
      frozen (hz u (fun h => out (.inr (.inr (.inr h))))) rpath ks'


theorem combined (q l r : ℕ) :
    WhirGkrTrials.risk q (l * 2^36) 1638 + WhirGkrTrials.risk q (r * 2^36) 1638 =
      (q : ENNReal) * (((((l+r) * 2^36 * 1642 : ℕ)) : ENNReal) / WhirParameters.goldExt4Size) := by
  simp only [WhirGkrTrials.risk,WhirGkrTrials.cost,← mul_add,div_eq_mul_inv,← add_mul]
  push_cast
  ring

theorem numeric (q l r bits : ℕ) (hq : q ≤ 2^128) (lim : bits ≤ 245)
    (fit : (l+r) * 2^36 * 1642 * 2^(bits+1) ≤ WhirParameters.goldExt4Size) :
    risk q l r ≤ (q : ENNReal) * (1 / 2^bits) := by
  have small : (((l+r) * 2^36 * 1642 : ℕ) : ENNReal) / WhirParameters.goldExt4Size ≤
      1 / 2^(bits+1) := by
    have nz : 0 < WhirParameters.goldExt4Size := by decide +kernel
    rw [ENNReal.div_le_iff (by positivity) (by finiteness),mul_comm (1 / 2^(bits+1) : ENNReal),
      ← mul_div_assoc,mul_one]
    rw [ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (by finiteness))]
    exact_mod_cast fit
  have cache := WhirForkCache.numeric q hq
  rw [risk,combined,freezeRisk]
  refine (add_le_add (add_le_add (add_le_add cache (add_le_add cache cache)) cache)
    (mul_le_mul_of_nonneg_left small bot_le)).trans ?_
  simp only [← mul_add]
  apply mul_le_mul_of_nonneg_left _ bot_le
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add,ENNReal.toReal_div,ENNReal.toReal_pow,ENNReal.toReal_one,
    ENNReal.toReal_ofNat]
  have h : (2:ℝ)^bits ≤ 2^245 := by gcongr; norm_num
  rw [pow_succ _ bits]
  field_simp
  linarith

theorem singleton (q : ℕ) (hq : q ≤ 2^128) :
    risk q 1 1 ≤ (q : ENNReal) * (1 / 2^207) :=
  numeric q 1 1 207 hq (by decide) (by decide +kernel)

theorem lists (q l r : ℕ) (hq : q ≤ 2^128) (cap : l+r ≤ 2^36) :
    risk q l r ≤ (q : ENNReal) * (1 / 2^172) :=
  numeric q l r 172 hq (by decide)
    ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ cap))).trans
      (by decide +kernel))

end
noncomputable section
open WhirLiftSource (Lift Rep entry)
open WhirLiftPhysical (Physical tables folded logical root)
open WhirGkrTree (Identity)
open WhirGkrTerminal (Column compression req)
open WhirLookupLayout (Req assignment)
open WhirGkrRewind (Table)

variable {s : Setup} {n m b : ℕ}

/-- Public column descriptions contain digest references and no terminal
wire values, offsets or challenge-dependent choices of alias representatives. -/
structure Schema (s : Setup) where
  logical : Req s.keys → ℕ
  columns : Req s.keys → Column Digest

def rename {D : Type} (root : D → Digest) : Column D → Column Digest
  | .tuple k slot => .tuple k (fun i => root (slot i))
  | .affine offset k term => .affine offset k (fun i => ((term i).1,root (term i).2))

theorem renamed {D : Type} (root : D → Digest) (col : Column D) (y : K) (v : Digest → K) :
    compression y v (rename root col) = compression y (v ∘ root) col := by
  cases col <;> rfl

def schema (d : Data s) : Schema s :=
  ⟨d.logical,fun j => rename d.bank.root (d.columns j)⟩

abbrev Words (s : Setup) := Digest → Table (s.layers+1)

def evaluate (desc : Schema s) (words : Words s) (ds : Draws s) : Level s (s.layers+1) :=
  fun i =>
    let pair := ds (assignment s.keys i)
    ![fun u => if (FlatMatrixFold.index _ u).val < desc.logical (req i) then 1 else 0,
      fun u => pair.2 + compression pair.1 (fun digest => words digest u) (desc.columns (req i))]

def Agrees (d : Data s) (t : Tables d) (words : Words s) :=
  ∀ i, words (d.bank.root i) = WhirGkrTree.full d.shape (t (d.bank.root i))

theorem evaluated (c : Chain s n m) (d : Data s) (t : Tables d) (words : Words s)
    (agreement : Agrees d t words) :
    evaluate (schema d) words c.stage.draws = leaf c d t := by
  funext i l
  have eq (u : MatrixFold.Cube (s.layers+1)) : (fun digest => words digest u) ∘ d.bank.root =
      fun j => WhirGkrTree.full d.shape (t (d.bank.root j)) u := by
    funext j
    exact congrFun (agreement j) u
  simp only [evaluate,schema,renamed,eq,leaf,WhirGkrTerminal.expected,WhirGkrTerminal.challenge]
  rfl

def fromCache (desc : Parent → Schema s) (words : Parent → Cache → Fin b → Words s) : Book s b :=
  fun p old ds j => evaluate (desc p) (words p old j) ds

def fixed (desc : Schema s) (words : Words s) : Book s 1 :=
  fromCache (fun _ => desc) (fun _ _ _ => words)

variable {S R : Type} {pr : Digest} {step : S → OracleMachine.Command S R}
    {start : S} {q index : ℕ} {w : World} {comm : Commitments}
    {c : Chain s n m} {d : Data s} {z : Lift c d} {a aux : Memory}

theorem fixed_source {desc : Schema s} {words : Words s}
    (result : Conclusion pr (fixed desc words) step start q index w comm c d z a aux)
    (v : Physical c d z) (publicSchema : desc = schema d)
    (agreement : Agrees d (tables c d z v) words)
    (wrong : ¬ Identity c d (tables c d z v) a aux) :
    ∃ i : Rep d, ∃ j : Fin (z.count i), ∃ lane,
      folded c d z v i j lane ≠ WhirPulled.clear (entry (z.rows i) j) a lane := by
  obtain ⟨p,first,post,_,h⟩ := result
  subst desc
  exact h v (fun _ _ _ _ _ => ⟨0,evaluated c d _ words agreement⟩) wrong


theorem representatives (v : Physical c d z) (words : Words s)
    (h : ∀ i : Rep d, words (root d i) = WhirGkrTree.full d.shape (logical c d z v i)) :
    Agrees d (tables c d z v) words := by
  intro i
  let j : Rep d := ⟨WhirUsedSources.rep d.bank i,WhirUsedSources.fixed d.bank i⟩
  have eq : root d j = d.bank.root i := WhirUsedSources.same_root d.bank i
  rw [← eq,tables,(WhirLiftPhysical.unique d).extend_apply]
  exact h j

theorem cached_source (desc : Parent → Schema s) (words : Parent → Cache → Fin b → Words s)
    (result : Conclusion pr (fromCache desc words) step start q index w comm c d z a aux) :
    ∃ p first post, Located pr step start q index w comm c p first post ∧
      ∀ v : Physical c d z, desc p = schema d →
      (∀ tag ∈ [muTag,alphaTag,rhoTag], ∀ xs : Input, head c first <+: xs → xs <+: post →
        ∃ i, ∀ j : Rep d, words p (oldAt step start q pr tag xs w) i (root d j) =
          WhirGkrTree.full d.shape (logical c d z v j)) →
      ¬ Identity c d (tables c d z v) a aux →
      ∃ i : Rep d, ∃ j : Fin (z.count i), ∃ lane,
        folded c d z v i j lane ≠ WhirPulled.clear (entry (z.rows i) j) a lane := by
  obtain ⟨p,first,post,loc,h⟩ := result
  refine ⟨p,first,post,loc,?_⟩
  intro v matchSchema incl
  apply h v
  intro tag mem xs lo hi
  obtain ⟨i,ok⟩ := incl tag mem xs lo hi
  refine ⟨i,?_⟩
  rw [fromCache,matchSchema]
  exact evaluated c d _ _ (representatives v _ ok)

end
end FormalProof4FHE.HasteBoots.WhirGkrBooks
