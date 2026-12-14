module
public import FormalProof4FHE.HasteBoots.WhirPublicRounds

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirFinalPath
open WhirGoldFour (K)
open WhirGroupSlots (Info Blocks Table)
open WhirMultiProof (Cache Quartic Verified ExtProof extWord ext ext_final extValue mixed)
open WhirCacheAgreement (Commitments)
open WhirBatchBridge (base)
open WhirAuxMask (Opens frozenMask)
open WhirCosetEvaluation (inverses domain powEval)
open WhirCosetFold (fold)
open WhirOpeningRows (Flat Accepted unique destination Execution extValueAt connects ext_connects mix_eq)
open WhirSharedSumcheck (State)
open WhirOodBinding (Config Edge Auxiliary Ticket Node BlockTrace Connects Ends Chain put)
open WhirFoldTransfer (Attempt covered Draws vertices)
open WhirSharedMachine (history)
open WhirAuthenticatedChain (Slot snapshot Snapshot ext_accept)
open WhirMerkleCache (cache)
open WhirJointQueries (positions powInput)
open WhirMachinePrefixes (powPass)
open NativeRootMessage (Digest)
open InputIndexedOracle (World block)
noncomputable section

variable {S R : Type} (step : S → OracleMachine.Command S R) (start : S) (q : ℕ)
    (slots : Fin 8 → Slot S R) (u : World)
    {bits arity depth num g : ℕ}


open WhirSharedPath (VerifiedExt Instance initialState pack sourceWord suffix)
open WhirOpeningRows (constraints)
open WhirSharedSumcheck (folds)
open WhirFinalWeights (save Saved lhs rebuild accepted)
open WhirPublicRounds (Public Block execute block_ok)

structure Effect (n d : ℕ) (s e : State K) (xs : List K) (a : Saved K) : Prop where
  length : xs.length = n
  size : e.size = 2^d
  weight : e.weight = a.apply d (folds xs s.weight)

variable (cfg : Edge S R q bits arity depth num g)

def Middle (round : ℕ) (ctx : Digest) (src : Node (depth+arity)) (dst : Node depth)
    (xs : List K) (saved : Saved K) :=
  ∃ (a : Ticket cfg.r bits arity) (e : State K) (gamma : K) (blocks : ℕ → Fin (2^arity) → Quartic),
    let response := extValueAt num cfg a blocks
    src.root = cfg.src a.word ∧ dst = destination u num cfg a e response gamma ∧
    VerifiedExt step start q slots u round ctx a.word blocks (unique a u num) ∧
    xs = List.ofFn a.alpha ∧ saved = save (constraints cfg.w a u num depth response e) gamma ∧
    Public u round step start cfg a src.state e response gamma


theorem middle {round : ℕ} {ctx : Digest} {src : Node (depth+arity)} {dst : Node depth}
    {xs : List K} {saved : Saved K} (size : src.state.size = 2^(depth+arity)) (limit : num ≤ 106)
    (h : Middle step start q slots u cfg round ctx src dst xs saved) :
    WhirSharedPath.Middle step start q slots u cfg round ctx src dst ∧
    Effect arity depth src.state dst.state xs saved := by
  obtain ⟨a,e,gamma,blocks,eq,rfl,ok,rfl,rfl,run⟩ := h
  obtain ⟨tr,len,wt⟩ := execute u round step start cfg a _ e _ gamma size limit run
  exact ⟨⟨a,e,gamma,blocks,eq,rfl,ok,tr⟩,List.length_ofFn,len,wt⟩

variable (aux : Auxiliary S R q g)

def Last (ctx : Digest) (src : Node 7) (w : ℕ → K)
    (x y z : List K) (A B C : Saved K) :=
  ∃ (a : Attempt 13 1) (e : State K) (blocks : ℕ → Fin 2 → Quartic),
    let c := aux.last
    let js := (positions a.seed a.nonce 13 34 u).mergeSort.dedup
    src.root = c.src a.word ∧
    Block c u (history step q start u).2 3 a.word a.alpha src.state e ∧
    covered step start q aux.pick 34 a u ∧
    a.seed.1.length = 32 ∧
    powPass (2^(24-g)) (block u (powInput a.seed a.nonce) 0 64) ∧
    VerifiedExt step start q slots u 3 ctx a.word blocks js ∧
    (∀ j ∈ js, ∃ i : Fin (2^13), i.val = j ∧
      fold (inverses c.w 1 i) 1 (fun l => extValue (blocks j l)) a.alpha =
        powEval 6 a.target (domain (c.w^(2^1)) 13 i)) ∧
    lhs (rebuild (x ++ y ++ z ++ List.ofFn a.alpha) w A B C) a.target = e.sigma

open WhirGateWire (Four)
open WhirBatchBridge (Data packet)
open WhirInstanceFrame (weights sigma Claims)
open WhirEtaBase (Packet)
open WhirOpeningRows (value)

variable (inst : Instance) (old : Cache) (a : Data) (beta eta : K)

def First (dst : Node 13) (xs : List K) (saved : Saved K) :=
  ∃ (ticket : Ticket aux.first.r 15 2) (e : State K) (gamma : K)
      (b : Blocks) (m : Flat) (table : Table),
    let response := value aux.first.w eta ticket.alpha b m
    ticket.word = sourceWord inst old eta ∧
    dst = destination u 106 aux.first ticket e response gamma ∧
    Accepted b m inst.groups table inst.commitments (cache step start q u) inst.maskRoot
      (unique ticket u 106) ∧
    xs = List.ofFn ticket.alpha ∧
    saved = save (constraints aux.first.w ticket u 106 13 response e) gamma ∧
    Public u 0 step start aux.first ticket (initialState inst a beta eta) e response gamma


theorem first {dst : Node 13} {xs : List K} {saved : Saved K}
    (h : First step start q u aux inst old a beta eta dst xs saved) :
    WhirSharedPath.First step start q u aux inst old a beta eta dst ∧
    Effect 2 13 (initialState inst a beta eta) dst.state xs saved := by
  obtain ⟨ticket,e,gamma,b,m,table,word,rfl,checked,rfl,rfl,run⟩ := h
  obtain ⟨tr,len,wt⟩ := execute u 0 step start aux.first ticket (initialState inst a beta eta)
    e _ gamma rfl (by decide) run
  exact ⟨⟨ticket,e,gamma,b,m,table,word,rfl,checked,tr⟩,List.length_ofFn,len,wt⟩

def Run :=
  ∃ (one : Node 13) (two : Node 10) (three : Node 7) (x y z : List K) (A B C : Saved K),
    First step start q u aux inst old a beta eta one x A ∧
    Middle step start q slots u aux.second 1 inst.commitments.ctx one two y B ∧
    Middle step start q slots u aux.third 2 inst.commitments.ctx two three z C ∧
    Last step start q slots u aux inst.commitments.ctx three (weights a beta) x y z A B C

theorem replay (h : Run step start q slots u aux inst old a beta eta) :
    WhirSharedPath.Run step start q slots u aux inst old a beta eta := by
  obtain ⟨one,two,three,x,y,z,A,B,C,hx,hy,hz,last⟩ := h
  obtain ⟨p,X⟩ := first step start q u aux inst old a beta eta hx
  obtain ⟨r,Y⟩ := middle step start q slots u aux.second X.size (by decide) hy
  obtain ⟨s,Z⟩ := middle step start q slots u aux.third Y.size (by decide) hz
  obtain ⟨ticket,e,blocks,eq,loop,cover,len,pow,hv,hits,check⟩ := last
  obtain ⟨tr,draws,wt⟩ := block_ok aux.last u 3 step start ticket.word ticket.alpha
    three.state e Z.size loop
  refine ⟨one,two,three,p,r,s,ticket,e,blocks,eq,tr,cover,draws,len,pow,hv,hits,?_⟩
  rw [Z.weight,Y.weight,X.weight] at wt
  exact accepted x y z (List.ofFn ticket.alpha) (weights a beta) ticket.target A B C
    X.length Y.length Z.length List.length_ofFn e wt tr.1 check

open WhirAuxWire (Context Proof Path firstInput data instanceAt)
open WhirGateLoop (Checks result)
open WhirGateLayout (terminal)
open WhirGateCubic (Correct)
open WhirEtaBase (Extraction cross)
open WhirPriorScalars (View Ready)
open WhirCacheAgreement (oldAt)
open WhirSharedSumcheck (etaTag)
open NativeTranscript (Observation)
open InputIndexedOracle (Input law)
open MeasureTheory

variable {r n m k : ℕ} [NeZero k] (pr : Digest) (s : Context r n m k)

theorem sound (hq : q ≤ 2^128) (threshold : WhirEtaCounting.initial.A ≤ aux.first.cert.A) :
    ∃ exc : Set World, law exc ≤ WhirGateTransfer.budget q n + WhirCacheAgreement.risk q ∧
      ∀ world ∉ exc, ∀ (proof : Proof k)
        (path : Path pr s world (history step q start world).2 proof) (v : View r)
        (groups : Info) (claims : Four) (root : Digest) (mask : Quartic),
        let pe := path.c ++ path.later
        let old := oldAt step start q pr etaTag pe world
        let inst : Instance := ⟨s.roots (firstInput pr s proof path),groups,claims,root,mask⟩
        let a := data pr s proof path v
        let c := instanceAt pr s proof path v
        let P := pack inst old a path.beta
        path.later = suffix inst →
        Claims a path.beta claims → Ready pr pe s.old world v → Checks proof.batch →
        Run step start q slots world aux inst old a path.beta path.eta →
        (∀ i, WhirMultiProof.metadata inst.commitments.ctx old (inst.commitments.roots i) = groups i) ∧
        ∃ extraction : Extraction (P.frame aux.first.toConfig),
          (cross extraction P.weights P.sent).actual = P.sent ∧
          ((terminal c (result proof.batch)).bind (extraction.base 0) (extraction.base 3)).Consistent ∧
          (∀ i, (c.equations i).value (extraction.base 0) (extraction.base 3) = 0) ∧
          Correct c (extraction.base 0) (extraction.base 3) := by
  obtain ⟨e,se,he⟩ := WhirSharedPath.sound step start q slots aux pr s hq threshold
  refine ⟨e,se,?_⟩
  intro world out proof path v groups claims root mask pe old inst a c P framed claimsOk prior checks trace
  exact he world out proof path v groups claims root mask framed claimsOk prior checks
    (replay step start q slots world aux inst old a path.beta path.eta trace)

open WhirClassicalRounds (aux14 Certificate)
open WhirPriorScalars (Request)
open WhirOodBinding (Root row)
open WhirSharedSumcheck (Shift)
open WhirPublicRounds (Replay message)
open WhirJointQueries (Log)

structure Readers (b k d : ℕ) where
  profile : Digest
  r : ℕ
  plan : Fin r → Request
  read : Input → View r → Replay b (d+k)

structure Links (S R : Type) (q b k d : ℕ) extends Readers b k d where
  dst : Input → View r → Root d
  pick : Fin (q+1) → Log (S ⊕ R) → Ticket r b k
  shift : Input → View r → Root d × Shift

structure Setup (S R : Type) (q g : ℕ) where
  w : K
  half : w^(2^16) = -1
  grind : g = 17 ∨ g = 18
  first : Links S R q 15 2 13
  second : Links S R q 13 3 10
  third : Links S R q 12 3 7
  last : Readers 13 1 6
  pick : Fin (q+1) → Log (S ⊕ R) → Attempt 13 1

def configure {b k d t : ℕ} {agr : ℚ} (readers : Readers b k d)
    (cert : Certificate (2^(b+k)) (2^(d+k)) agr)
    (params : WhirFoldTransfer.Params b k d t agr) (check : WhirOrdinary.Checked cert)
    (limit : cert.B ≤ 21) (w : K) (half : w^(2^(b+k-1)) = -1)
    (grind : g = 17 ∨ g = 18) : Config b k d t g where
  profile := readers.profile
  r := readers.r
  plan := readers.plan
  agr := agr
  params := params
  grind := grind
  cert := cert
  check := check
  limit := limit
  read := fun pre v => (readers.read pre v).pending
  w := w
  half := half
  states := fun i pre v =>
    let info := readers.read pre v
    put info.current (folds info.past (row info.src i))
  msg := message

def link {b k d t : ℕ} {agr : ℚ} (l : Links S R q b k d)
    (cert : Certificate (2^(b+k)) (2^(d+k)) agr)
    (params : WhirFoldTransfer.Params b k d t agr) (check : WhirOrdinary.Checked cert)
    (limit : cert.B ≤ 21) (w : K) (half : w^(2^(b+k-1)) = -1)
    (grind : g = 17 ∨ g = 18) : Edge S R q b k d t g where
  toConfig := configure l.toReaders cert params check limit w half grind
  dst := l.dst
  pick := l.pick
  shifts := fun i pre v =>
    let info := l.shift pre v
    {info.2 with base := put info.2.base (row info.1 i)}

theorem square (n : ℕ) (w : K) (h : w^(2^(n+1)) = -1) : (w*w)^(2^n) = -1 := by
  rw [← sq,← pow_mul,mul_comm 2,← pow_succ]
  exact h

def Setup.build (s : Setup S R q g) : Auxiliary S R q g := by
  have h1 := square 15 s.w s.half
  have h2 := square 14 _ h1
  have h3 := square 13 _ h2
  have ok := WhirOrdinary.all_checked.2.2.2.2
  exact ⟨link q s.first (aux14 (0 : Fin 4)) (WhirFoldTransfer.scheduled 0) (ok (0 : Fin 4)) (by decide +kernel)
      _ s.half s.grind,
    link q s.second (aux14 (1 : Fin 4)) (WhirFoldTransfer.scheduled 1) (ok (1 : Fin 4)) (by decide +kernel)
      _ h1 s.grind,
    link q s.third (aux14 (2 : Fin 4)) (WhirFoldTransfer.scheduled 2) (ok (2 : Fin 4)) (by decide +kernel)
      _ h2 s.grind,
    configure s.last (aux14 (3 : Fin 4)) (WhirFoldTransfer.scheduled 3) (ok (3 : Fin 4)) (by decide +kernel)
      _ h3 s.grind,s.pick⟩

theorem scheduled (setup : Setup S R q g) (hq : q ≤ 2^128) :
    ∃ exc : Set World, law exc ≤ WhirGateTransfer.budget q n + WhirCacheAgreement.risk q ∧
      ∀ world ∉ exc, ∀ (proof : Proof k)
        (path : Path pr s world (history step q start world).2 proof) (v : View r)
        (groups : Info) (claims : Four) (root : Digest) (mask : Quartic),
        let pe := path.c ++ path.later
        let old := oldAt step start q pr etaTag pe world
        let inst : Instance := ⟨s.roots (firstInput pr s proof path),groups,claims,root,mask⟩
        let a := data pr s proof path v
        let c := instanceAt pr s proof path v
        let P := pack inst old a path.beta
        path.later = suffix inst →
        Claims a path.beta claims → Ready pr pe s.old world v → Checks proof.batch →
        Run step start q slots world (Setup.build q setup) inst old a path.beta path.eta →
        (∀ i, WhirMultiProof.metadata inst.commitments.ctx old (inst.commitments.roots i) = groups i) ∧
        ∃ extraction : Extraction (P.frame (Setup.build q setup).first.toConfig),
          (cross extraction P.weights P.sent).actual = P.sent ∧
          ((terminal c (result proof.batch)).bind (extraction.base 0) (extraction.base 3)).Consistent ∧
          (∀ i, (c.equations i).value (extraction.base 0) (extraction.base 3) = 0) ∧
          Correct c (extraction.base 0) (extraction.base 3) := by
  exact sound step start q slots (Setup.build q setup) pr s hq (le_refl _)

end
end FormalProof4FHE.HasteBoots.WhirFinalPath
