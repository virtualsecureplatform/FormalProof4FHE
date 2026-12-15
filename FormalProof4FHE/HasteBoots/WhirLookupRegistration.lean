module
public import FormalProof4FHE.HasteBoots.WhirLookupLayout
public import FormalProof4FHE.HasteBoots.WhirLookupTop
public import FormalProof4FHE.HasteBoots.WhirDeltaExecution

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirLookupRegistration
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirGoldFour (K)
open WhirLookupRetry (Values attach challenges decoded width plan tape replay decode)
open WhirLookupTop (Top Layout first frame read extracted)
open WhirLookupLayout (Key count rows assignment)
open WhirLookupWeights (group accepts build)
open WhirMultiplicity (Registration)
open WhirDeltaParent (Parent child deltaTag)
open WhirDeltaTransfer (Source Receipt)
open WhirDeltaExecution (Built beginChild)
open WhirForkExecution (Check Passed next sampled returned scalar)
open WhirSharedMachine (shared history)
open WhirCacheAgreement (Commitments)
open WhirMultiProof (extValue)
noncomputable section

structure Setup where
  keys : List Key
  off : ℕ
  layers : ℕ
  fits : first off (WhirLookupLayout.length keys) layers + 28 * WhirLookupLayout.slots keys ≤
    WhirStageWeights.usable

variable (s : Setup)

def layout : Layout :=
  ⟨s.off,WhirLookupLayout.length s.keys,s.layers,count s.keys,
    WhirLookupLayout.slots s.keys,assignment s.keys,s.fits⟩

abbrev Sums := Fin (WhirLookupLayout.slots s.keys) → K
abbrev Draws := Values (count s.keys)

def register (ds : Draws s) (sums : Sums s) (z : K) : Registration :=
  ⟨_,_,WhirLookupTop.capacity (layout s),count s.keys,
    fun g => group (attach (rows s.keys g) (ds g).1) (ds g).2,z,_,
    WhirLookupTop.slots (layout s) sums⟩

theorem slot_safe (ds : Draws s) (sums : Sums s) (z : K) (i : Fin (register s ds sums z).slots) :
    ((register s ds sums z).sums i).offset + 4 ≤ WhirStageWeights.usable :=
  WhirLookupTop.safe (layout s) sums i

variable (pr : Digest)

def startPos (p : Parent) := (child pr p (fun _ => 0)).input.length

theorem start_eq (p : Parent) (u : World) : (child pr p u).input.length = startPos pr p := by
  unfold startPos child
  simp only [TypedTranscriptChild.identityExecute,beginField,finishField,NativeTranscript.receipt,NativeTranscript.query,
    ObservationReplay.run_bind,CanonicalTranscriptSampler.run_pure,WriterT.run_mk,
    NativeExtensionRequest.prepare,appendBytes,absorb,List.length_append,
    TranscriptFrame.encode_length,bytes,List.length_ofFn,NativeChildSeedView.forkChild_input,
    NativeChildSeedView.seededFrames,TranscriptFrame.encodeMany]

def source : Source := ⟨width,plan,fun p xs v =>
  let ds := decode pr (tape xs v) xs.length _ (rows s.keys) (startPos pr p)
  register s ds.2 (read _ (xs.drop ds.1)) 0⟩

structure Branch where
  parent : Parent
  top : Top (WhirLookupLayout.slots s.keys)
  layers : Input → Draws s → Check Input

variable (fuel attempts : ℕ)
def verify (b : Branch s) : Check Built :=
  next (beginChild pr b.parent) fun t =>
  next (challenges pr fuel attempts _ (rows s.keys) t.input) fun ds =>
  next (b.layers (ds.1 ++ frame b.top) ds.2) fun rest =>
  next (scalar pr fuel deltaTag (ds.1 ++ (frame b.top ++ rest))) fun z =>
  let a := register s ds.2 (fun i => extValue (b.top.sums i)) z.2
  next (.pure (build a)) fun weights =>
  .pure (some (a,weights))

variable {S R : Type} {step : S → OracleMachine.Command S R} {start : S} {q : ℕ}
variable {w : World} {log : List Observation} {b : Branch s} {a : Registration} {weights : ℕ → K}

theorem stable {ds : Input × Draws s} (rest : Input)
    (hd : Passed w log (challenges pr fuel attempts _ (rows s.keys) (child pr b.parent w).input) ds) :
    let xs := ds.1 ++ (frame b.top ++ rest)
    ∃ N, ∀ f ≥ N, WhirDeltaTransfer.recover pr (source s pr) b.parent xs f w =
      register s ds.2 (fun i => extValue (b.top.sums i)) 0 := by
  intro xs
  obtain ⟨N,get⟩ := (decoded pr fuel hd).2.2 xs (List.prefix_append _ _)
  refine ⟨N,fun f hf => ?_⟩
  let v := decode pr (replay pr xs w f) xs.length _ (rows s.keys) (startPos pr b.parent)
  have eq : v = (ds.1.length,ds.2) := by
    unfold v
    rw [← start_eq pr b.parent w]
    exact get f hf
  change register s v.2 (read _ (xs.drop v.1)) 0 = _
  rw [eq]
  simp only [xs,List.drop_left,extracted]

theorem valid {ds : Input × Draws s} {pre : Input} (sums : Sums s) (z : K)
    (hd : Passed w log (challenges pr fuel attempts _ (rows s.keys) pre) ds) :
    ∃ v, build (register s ds.2 sums z) = some v := by
  have good := (decoded pr fuel hd).2.1
  cases eq : build (register s ds.2 sums z) with
  | some v => exact ⟨v,rfl⟩
  | none =>
    obtain ⟨g,i,bad⟩ := (WhirLookupWeights.rejected _).mp eq
    have accept := good g
    unfold accepts at accept
    have nz := (of_decide_eq_true accept).2 i
    apply False.elim
    apply nz
    rw [← WhirLookupWeights.row_add]
    exact bad

theorem verified {j : Fin 4} {c : Commitments}
    (aux : c.roots 0 = b.parent.aux) (mult : c.roots j = b.parent.mult)
    (ok : Passed w (history step q start w).2 (verify s pr fuel attempts b) (a,weights)) :
    Receipt step start q pr b.parent.early.length (source s pr) j w c a ∧
    a.count = count s.keys ∧
    (∀ i, (a.sums i).offset + 4 ≤ WhirStageWeights.usable) ∧
    (∀ g i, (a.groups g).denom i ≠ 0) ∧
    (∀ i : Fin a.length, weights i.val * a.delta = WhirMultiplicity.vector a j i.val) := by
  unfold verify at ok
  obtain ⟨t,ht,ok⟩ := WhirForkExecution.split ok
  simp only [Passed,beginChild,OracleProgram.run_bind,ObservationReplay.run_bind,
    OracleProgram.run,CanonicalTranscriptSampler.run_pure,List.append_nil] at ht
  have eq : t = child pr b.parent w := Option.some.inj (ht.1.symm.trans (WhirDeltaParent.actual _ _ _))
  subst t
  obtain ⟨ds,hd,ok⟩ := WhirForkExecution.split ok
  obtain ⟨rest,_,ok⟩ := WhirForkExecution.split ok
  obtain ⟨z,hz,ok⟩ := WhirForkExecution.split ok
  obtain ⟨v,hv,last⟩ := WhirForkExecution.split ok
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (returned last)
  have success : build _ = some v := hv.1
  refine ⟨⟨b.parent,ds.1 ++ (frame b.top ++ rest),z.1,_,rfl,ht.2,
    (decoded pr fuel hd).1.trans (List.prefix_append _ _),sampled pr fuel hz,
    stable s pr fuel attempts (b := b) rest hd,rfl,aux,mult⟩,rfl,
    slot_safe s _ _ _,?_,WhirLookupWeights.installed _ success j⟩
  intro g i zero
  have bad := (WhirLookupWeights.rejected _).mpr ⟨g,i,zero⟩
  rw [success] at bad
  contradiction

open WhirMultiplicity (Body Lookup prepare publicData circuit)
open WhirForkVerifier (Machine Result Wire Output pipeline stage inst)
open WhirGateLayout (terminal)
open WhirGateCubic (Correct)
open WhirGateLoop (result)
open WhirSharedSumcheck (etaTag)
open WhirSharedPath (pack)
open WhirCacheAgreement (oldAt)
open WhirEtaBase (Extraction cross)
open WhirDeltaGroups (Separated)
open WhirLookupGroups (extra)
open TranscriptFrame (Frame Valid)
open NativeUsizeMessage (Usize)

structure Start (index : ℕ) where
  early : List Frame
  atIndex : early.length = index
  valid : ∀ f ∈ early, Valid f
  m : Usize
  aux : Digest

structure Packet (config : Setup) where
  between : List Frame
  valid : ∀ f ∈ between, Valid f
  mult : Digest
  top : Top (WhirLookupLayout.slots config.keys)
  layers : Input → Draws config → Check Input

variable {index k : ℕ}
def branch (st : Start index) (x : Packet s) : Branch s :=
  ⟨⟨st.early,st.m,st.aux,x.between,x.mult,st.valid,x.valid⟩,x.top,x.layers⟩

structure Finish (k : ℕ) where
  prior : List Frame
  valid : ∀ f ∈ prior, Valid f
  counts : Usize × Usize × Usize
  gate : Digest
  body : Body k

variable {n m g : ℕ} (br ks : Setup)
def parent (st : Start index) (l : Packet br) (r : Packet ks) (o : Finish k) : WhirAuxFork.Parent :=
  ⟨o.prior,o.valid,o.counts.1,o.counts.2.1,o.counts.2.2,st.aux,l.mult,r.mult,o.gate⟩

structure Prelude (index k : ℕ) where
  initial : Check (Start index × Packet br)
  second : Start index → Packet br → Built → Check (Packet ks)
  finish : Start index → Packet br → Built → Packet ks → Built → Check (Finish k)
  gate : Option (List Observation → Prop) := none

variable (mode : Prelude br ks index k)

def rawBefore : Check (WhirAuxFork.Parent × Body k) :=
  next mode.initial fun (st,l) =>
  next (verify br pr fuel attempts (branch br st l)) fun x =>
  next (mode.second st l x) fun r =>
  next (verify ks pr fuel attempts (branch ks st r)) fun y =>
  next (mode.finish st l x r y) fun o =>
  .pure (some (parent br ks st l r o,o.body))

/-- Postprocess an oracle program using its own responses. Only the leaf
result can change, and every intermediate command remains identical. -/
def monitor {A B : Type} : OracleProgram.Program A →
    (List Observation → A → B) → OracleProgram.Program B
  | .pure a, f => .pure (f [] a)
  | .start x p, f => .start x (monitor p (fun l => f (.start x :: l)))
  | .read x i n p, f => .read x i n fun ys =>
      monitor (p ys) (fun l => f (.output x i ys :: l))
  | .hash x p, f => .hash x fun d =>
      monitor (p d) (fun l => f (.hash x (List.ofFn d) :: l))

theorem monitored {A B : Type} (p : OracleProgram.Program A) (u : World)
    (f : List Observation → A → B) :
    (OracleProgram.run (monitor p f) u).run =
      let r := (OracleProgram.run p u).run
      (f r.2 r.1,r.2) := by
  induction p generalizing f with
  | pure => rfl
  | start x p ih =>
    simp only [monitor,OracleProgram.run,ObservationReplay.run_bind,ih]
    rfl
  | read x i n p ih =>
    simp only [monitor,OracleProgram.run,ObservationReplay.run_bind,ih]
    rfl
  | hash x p ih =>
    simp only [monitor,OracleProgram.run,ObservationReplay.run_bind,ih]
    rfl

def plain : Prelude br ks index k := { mode with gate := none }

open scoped Classical in
def before : Check (WhirAuxFork.Parent × Body k) :=
  match mode.gate with
  | none => rawBefore pr fuel attempts br ks mode
  | some test => monitor (rawBefore pr fuel attempts br ks mode)
      (fun l a => if test l then a else none)

def Allowed (u : World) :=
  match mode.gate with
  | none => True
  | some test => test (OracleProgram.run (rawBefore pr fuel attempts br ks mode) (shared u)).run.2

theorem released {u : World} {obs : List Observation} {a}
    (ok : Passed u obs (before pr fuel attempts br ks mode) a) :
    Allowed pr fuel attempts br ks mode u ∧ Passed u obs (rawBefore pr fuel attempts br ks mode) a := by
  unfold Allowed
  unfold before at ok
  cases hg : mode.gate with
  | none => rw [hg] at ok; exact ⟨trivial,ok⟩
  | some test =>
    simp only [hg,Passed,monitored] at ok
    split at ok
    next h => exact ⟨h,ok⟩
    next => cases ok.1

variable (ctx : Digest) (spec : WhirAuxFork.Parent → Lookup n m k)

/-- Only successful executions must agree with the auxiliary circuit data. -/
def Agrees :=
  ∀ w, Allowed pr fuel attempts br ks mode w → ∀ log st l x r y o,
    Passed w log mode.initial (st,l) →
    Passed w log (verify br pr fuel attempts (branch br st l)) x →
    Passed w log (mode.second st l x) r →
    Passed w log (verify ks pr fuel attempts (branch ks st r)) y →
    Passed w log (mode.finish st l x r y) o →
    let a := parent br ks st l r o
    (spec a).br = x.1 ∧ (spec a).ks = y.1

variable [NeZero k] (q : ℕ) (after : WhirAuxFork.Parent → Wire k → Output k → Check Unit)
theorem machine (link : Agrees pr fuel attempts br ks mode spec)
    (markers : Fin 8 → WhirAuthenticatedChain.Slot (Machine k) (Option (Result k)))
    (cfg : WhirFinalPath.Setup (Machine k) (Option (Result k)) q g) (hq : q ≤ 2^128) :
    ∃ exc : Set World, law exc ≤ WhirGateTransfer.budget q n + WhirCacheAgreement.risk q +
        extra q (count br.keys) (count ks.keys) ∧
      ∀ w ∉ exc, ∀ (a : WhirAuxFork.Parent) (p : Wire k) (o : Output k),
        let pub := publicData ctx spec
        let program := pipeline pr pub (prepare spec (before pr fuel attempts br ks mode)) fuel after
        let machineStep := @OracleProgramMachine.step (Option (Result k))
        (history machineStep q program w).1 = .inr (some (a,p,o)) →
        let old := oldAt machineStep program q pr etaTag o.preEta w
        let d := stage pub a p o.batch o.lin o.fold
        let i := inst pub a p d o.beta
        let c := circuit (spec a)
        let aux := WhirFinalPath.Setup.build q cfg
        let P := pack i old d o.beta
        WhirForkPath.Evidence machineStep program q markers w aux i old d o.beta o.eta →
        (∀ j, WhirMultiProof.metadata i.commitments.ctx old (i.commitments.roots j) = p.groups j) ∧
        ∃ e : Extraction (P.frame aux.first.toConfig),
          (cross e P.weights P.sent).actual = P.sent ∧
          ((terminal c (result o.batch)).bind (e.base 0) (e.base 3)).Consistent ∧
          (∀ j, (c.equations j).value (e.base 0) (e.base 3) = 0) ∧
          Correct c (e.base 0) (e.base 3) ∧
          Separated (spec a).br 1 (e.base 0) (e.base 1) ∧
          Separated (spec a).ks 2 (e.base 0) (e.base 2) := by
  obtain ⟨exc,size,good⟩ := WhirLookupGroups.machine ctx spec (before pr fuel attempts br ks mode)
    pr q fuel after index (source br pr) (source ks pr) (count br.keys) (count ks.keys) markers cfg hq
  refine ⟨exc,size,?_⟩
  intro u out a p o pub prog st done old d i c aux P run
  have head := (WhirForkVerifier.segment pr pub q (prepare spec (before pr fuel attempts br ks mode))
    fuel after u a p o done).1
  obtain ⟨⟨pa,body⟩,h,last⟩ := WhirForkExecution.split head
  have eq := (Prod.mk.inj (returned last)).1
  subst pa
  obtain ⟨allow,h⟩ := released pr fuel attempts br ks mode h
  obtain ⟨⟨initial,l⟩,hi,h⟩ := WhirForkExecution.split h
  obtain ⟨⟨x,v⟩,hx,h⟩ := WhirForkExecution.split h
  obtain ⟨r,hr,h⟩ := WhirForkExecution.split h
  obtain ⟨⟨y,z⟩,hy,h⟩ := WhirForkExecution.split h
  obtain ⟨o',ho,h⟩ := WhirForkExecution.split h
  have ha := (Prod.mk.inj (returned h)).1
  obtain ⟨ex,ey⟩ := link _ allow _ _ _ _ _ _ _ hi hx hr hy ho
  let cm := WhirForkCache.commits ctx a
  have left := verified br pr fuel attempts (j := 1) (c := cm) (by unfold cm; rw [← ha]; rfl)
    (by unfold cm; rw [← ha]; rfl) hx
  have right := verified ks pr fuel attempts (j := 2) (c := cm) (by unfold cm; rw [← ha]; rfl)
    (by unfold cm; rw [← ha]; rfl) hy
  have eb : (spec a).br = x := ha ▸ ex
  have ek : (spec a).ks = y := ha ▸ ey
  refine good u out a p o done ?_ ?_ ?_ ?_ run
  · rw [eb]; exact left.2.1.le
  · rw [ek]; exact right.2.1.le
  · rw [eb]
    have recpt := left.1
    rw [show (branch br initial l).parent.early.length = index from initial.atIndex] at recpt
    exact recpt
  · rw [ek]
    have recpt := right.1
    rw [show (branch ks initial r).parent.early.length = index from initial.atIndex] at recpt
    exact recpt

open WhirLookupLayout (insertKey unique slots)
open WhirPriorScalars (rate)
open scoped Classical

theorem merges (xs acc : List Key) :
    ((xs.foldl insertKey acc).map Key.reps).sum ≤
      (acc.map Key.reps).sum + (xs.map Key.reps).sum := by
  induction xs generalizing acc with
  | nil => simp
  | cons a xs ih =>
    rw [List.foldl_cons,List.map_cons,List.sum_cons]
    apply (ih _).trans
    unfold insertKey
    split
    · omega
    simp [add_assoc]

theorem sum_reps (xs : List Key) :
    (xs.map Key.reps).sum = ∑ i : Fin xs.length, (xs.get i).reps := by
  have eq := List.map_ofFn (f := xs.get) (g := Key.reps)
  rw [List.ofFn_get] at eq
  rw [eq,List.sum_ofFn]
  rfl

theorem group_limit : count s.keys ≤ 1152 := by
  have le : count s.keys ≤ slots s.keys := by
    have h := merges s.keys []
    rw [List.map_nil,List.sum_nil,zero_add,sum_reps,sum_reps] at h
    exact h
  have h := s.fits
  rw [(WhirStageWeights.layout 0).1] at h
  omega

theorem numeric (hq : q ≤ 2^128) :
    extra q (count br.keys) (count ks.keys) ≤ (q : ENNReal) * (1 / 2^172) := by
  have nz : 0 < WhirParameters.goldExt4Size := by decide +kernel
  have single (n : ℕ) (cap : n ≤ 1152) :
      rate q (2^33*n) ≤ (q : ENNReal) * (1 / (3*2^172)) := by
    unfold rate
    apply mul_le_mul_of_nonneg_left _ bot_le
    rw [ENNReal.div_le_iff (by positivity) (by finiteness),mul_comm (1 / (3*2^172) : ENNReal),
      ← mul_div_assoc,mul_one]
    rw [ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (by finiteness))]
    exact_mod_cast (Nat.mul_le_mul_right (3*2^172) (Nat.mul_le_mul_left (2^33) cap)).trans
      (show (2^33*1152)*(3*2^172) ≤ WhirParameters.goldExt4Size by decide +kernel)
  have cache := WhirForkCache.numeric q hq
  refine (add_le_add (add_le_add cache cache) (add_le_add (single _ (group_limit br)) (single _ (group_limit ks)))).trans ?_
  simp only [← mul_add]
  apply mul_le_mul_of_nonneg_left _ bot_le
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  norm_num [ENNReal.toReal_add]
end
end FormalProof4FHE.HasteBoots.WhirLookupRegistration
