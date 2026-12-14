module
public import FormalProof4FHE.HasteBoots.WhirOpeningRows

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirSharedPath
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

def VerifiedExt (round : ℕ) (ctx : Digest) (word : Fin (2^bits) → WhirCosetFold.Block K arity)
    (blocks : ℕ → Fin (2^arity) → Quartic) (js : List ℕ) :=
  ∃ (i : Fin 8) (old : Cache) (root : Digest) (path : List Digest),
    snapshot step start q (slots i) u = ⟨ctx,root,old,bits⟩ ∧
    word = extWord ctx round old root bits arity ∧
    Verified (fun j => ext ctx round j) blocks (cache step start q u) root bits js path

theorem verified {round : ℕ} {ctx : Digest} {word : Fin (2^bits) → WhirCosetFold.Block K arity}
    {blocks : ℕ → Fin (2^arity) → Quartic} {js : List ℕ}
    (auth : WhirAuthenticatedChain.All step start q slots u)
    (h : VerifiedExt step start q slots u round ctx word blocks js) :
    ∃ old root path, word = extWord ctx round old root bits arity ∧
      ExtProof ctx round old (cache step start q u) root bits blocks js path := by
  obtain ⟨i,old,root,path,eq,hw,ok⟩ := h
  have safe := auth i
  rw [eq] at safe
  exact ⟨old,root,path,hw,ext_accept safe ok⟩

variable (cfg : Edge S R q bits arity depth num g)

def Middle (round : ℕ) (ctx : Digest) (src : Node (depth+arity)) (dst : Node depth) :=
  ∃ (a : Ticket cfg.r bits arity) (e : State K) (gamma : K) (blocks : ℕ → Fin (2^arity) → Quartic),
    let response := extValueAt num cfg a blocks
    src.root = cfg.src a.word ∧ dst = destination u num cfg a e response gamma ∧
    VerifiedExt step start q slots u round ctx a.word blocks (unique a u num) ∧
    Execution u num step start cfg a src.state e response gamma

theorem mid {round : ℕ} {ctx : Digest} {src : Node (depth+arity)} {dst : Node depth}
    (auth : WhirAuthenticatedChain.All step start q slots u)
    (h : Middle step start q slots u cfg round ctx src dst) :
    Connects step start q cfg u src dst := by
  obtain ⟨a,e,gamma,blocks,rootEq,rfl,hv,run⟩ := h
  obtain ⟨_,_,_,word,ok⟩ := verified step start q slots u auth hv
  have hit := ext_connects u num step start cfg a src.state e blocks gamma word ok run
  rw [← rootEq] at hit
  exact hit

variable (aux : Auxiliary S R q g)

def Last (ctx : Digest) (src : Node 7) :=
  ∃ (a : Attempt 13 1) (e : State K) (blocks : ℕ → Fin 2 → Quartic),
    let c := aux.last
    let js := (positions a.seed a.nonce 13 34 u).mergeSort.dedup
    src.root = c.src a.word ∧
    BlockTrace step start q c.profile c.plan c.states c.msg u (c.src a.word) a.alpha src.state e ∧
    covered step start q aux.pick 34 a u ∧
    Draws c.profile c.plan c.read u (history step q start u).2 1
      (vertices (inverses c.w 1) a.word) a.alpha ∧
    a.seed.1.length = 32 ∧
    powPass (2^(24-g)) (block u (powInput a.seed a.nonce) 0 64) ∧
    VerifiedExt step start q slots u 3 ctx a.word blocks js ∧
    (∀ j ∈ js, ∃ i : Fin (2^13), i.val = j ∧
      fold (inverses c.w 1 i) 1 (fun l => extValue (blocks j l)) a.alpha =
        powEval 6 a.target (domain (c.w^(2^1)) 13 i)) ∧
    (put e a.target).Correct

theorem finish {ctx : Digest} {src : Node 7}
    (auth : WhirAuthenticatedChain.All step start q slots u)
    (h : Last step start q slots u aux ctx src) :
    Ends step start q aux.pick aux.last u src := by
  obtain ⟨a,e,blocks,eq,tr,cover,draws,len,pow,hv,hits,last⟩ := h
  obtain ⟨_,_,_,word,ok⟩ := verified step start q slots u auth hv
  exact ⟨a,e,eq,tr,cover,draws,ext_final len pow word ok hits,last⟩

open WhirGateWire (Four)
open WhirBatchBridge (Data packet)
open WhirInstanceFrame (weights sigma Claims)
open WhirEtaBase (Packet)
open WhirOpeningRows (value)

structure Instance where
  commitments : Commitments
  groups : Info
  claims : Four
  maskRoot : Digest
  maskClaim : Quartic

variable (inst : Instance) (old : Cache) (a : Data) (beta eta : K)

def initialState : State K :=
  ⟨2^15,0,weights a beta,sigma inst.claims inst.maskClaim eta⟩

def pack := packet inst.commitments old a beta (frozenMask old inst.maskRoot (extValue inst.maskClaim))

def sourceWord := mixed (b := 15) (base inst.commitments old)
    (frozenMask old inst.maskRoot (extValue inst.maskClaim)).proof inst.commitments.ctx eta

def First (dst : Node 13) :=
  ∃ (ticket : Ticket aux.first.r 15 2) (e : State K) (gamma : K)
      (b : Blocks) (m : Flat) (table : Table),
    let response := value aux.first.w eta ticket.alpha b m
    ticket.word = sourceWord inst old eta ∧
    dst = destination u 106 aux.first ticket e response gamma ∧
    Accepted b m inst.groups table inst.commitments (cache step start q u) inst.maskRoot
      (unique ticket u 106) ∧
    Execution u 106 step start aux.first ticket (initialState inst a beta eta) e response gamma

theorem first {dst : Node 13}
    (held : WhirCacheAgreement.All inst.commitments old (cache step start q u))
    (mask : Opens old (cache step start q u) inst.maskRoot)
    (h : First step start q u aux inst old a beta eta dst) :
    Connects step start q aux.first u
      ⟨aux.first.src (sourceWord inst old eta),initialState inst a beta eta⟩ dst ∧
    ∀ i, WhirMultiProof.metadata inst.commitments.ctx old (inst.commitments.roots i) = inst.groups i := by
  obtain ⟨ticket,e,gamma,b,m,table,word,rfl,checked,tr⟩ := h
  refine ⟨?_,fun i => (WhirGroupSlots.authenticated _ held checked.group i).1⟩
  rw [← word]
  apply connects u 106 step start aux.first ticket _ e _ gamma tr
  intro i hi
  rw [word]
  exact mix_eq _ _ _ b m i (extValue inst.maskClaim) held mask checked hi

def Run :=
  ∃ (one : Node 13) (two : Node 10) (three : Node 7),
    First step start q u aux inst old a beta eta one ∧
    Middle step start q slots u aux.second 1 inst.commitments.ctx one two ∧
    Middle step start q slots u aux.third 2 inst.commitments.ctx two three ∧
    Last step start q slots u aux inst.commitments.ctx three

theorem chain (auth : WhirAuthenticatedChain.All step start q slots u)
    (held : WhirCacheAgreement.All inst.commitments old (cache step start q u))
    (mask : Opens old (cache step start q u) inst.maskRoot)
    (h : Run step start q slots u aux inst old a beta eta) :
    Chain step start q aux u
      ⟨aux.first.src (sourceWord inst old eta),initialState inst a beta eta⟩ ∧
    ∀ i, WhirMultiProof.metadata inst.commitments.ctx old (inst.commitments.roots i) = inst.groups i := by
  obtain ⟨one,two,three,x,y,z,last⟩ := h
  obtain ⟨head,eq⟩ := first step start q u aux inst old a beta eta held mask x
  exact ⟨⟨one,two,three,head,mid step start q slots u aux.second auth y,
    mid step start q slots u aux.third auth z,finish step start q slots u aux auth last⟩,eq⟩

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

def bytes := TranscriptFrame.encode (WhirInstanceFrame.frame inst.commitments inst.groups inst.claims)
def suffix := bytes inst ++ WhirAuxMask.frame inst.maskRoot inst.maskClaim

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
  obtain ⟨e,se,he⟩ := WhirAuxMask.sound step start q pr s aux slots hq threshold
  refine ⟨e,se,?_⟩
  intro world out proof path v groups claims root mask pe old inst a c P framed claimsOk prior checks trace
  obtain ⟨auth,h⟩ := he world out
  have eq : path.c ++ path.later = (path.c ++ bytes inst) ++ WhirAuxMask.frame root mask := by
    rw [framed,suffix,List.append_assoc]
  obtain ⟨opened,accept⟩ := h proof path v _ root mask eq
  obtain ⟨held,accepts⟩ := accept prior checks
  obtain ⟨verifiedPath,metadata⟩ := chain step start q slots world aux inst old a path.beta path.eta
    auth held opened trace
  obtain ⟨wt,sg⟩ := WhirInstanceFrame.initial inst.commitments old a path.beta path.eta
    root mask claims claimsOk
  exact ⟨metadata,accepts (initialState inst a path.beta path.eta) rfl wt.symm sg.symm verifiedPath⟩

end
end FormalProof4FHE.HasteBoots.WhirSharedPath
