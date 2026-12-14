module
public import FormalProof4FHE.HasteBoots.WhirGkrSchedule

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirGkrTape
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirGoldFour (K)
open WhirLookupRegistration (Setup Draws startPos start_eq)
open WhirLookupLayout (slots rows)
open WhirGkrExecution (muTag zkTag alphaTag rhoTag)
open WhirGkrSchedule (At Timeline childrenAt muAt beginAt rhoAt maskAt)
open WhirGkrLayout (Index Chain)
open WhirGateWire (ordinal four four_size scalar scalar_size chunk readFour)
open WhirMultiProof (array_len)
open WhirPriorScalars (Request View scan readOne)
open WhirLookupRetry (coordinate challenges decoded)
open WhirForkExecution (Passed)
open WhirDeltaParent (Parent child)
open WhirGateLoop (record receipt stride_pos)
open WhirRowReplay (stride)
open WhirSharedMachine (shared)
open WhirLookupTop (Top frame)
noncomputable section

variable {s : Setup} {n m : ℕ} (pr : Digest)

abbrev width (xs : Input) := WhirLookupRetry.width xs + 4 * xs.length
def tag : Fin 4 → Input := ![muTag,zkTag,alphaTag,rhoTag]

def plan (xs : Input) : Fin (width xs) → Request :=
  Fin.append (WhirLookupRetry.plan xs) fun j =>
    let p : Fin 4 × Fin xs.length := finProdFinEquiv.symm j
    ⟨tag p.1,p.2.val⟩

def retry (xs : Input) (v : View (width xs)) : WhirLookupRetry.Tape :=
  WhirLookupRetry.tape xs (fun i => v (i.castAdd (4 * xs.length)))

def read (xs : Input) (v : View (width xs)) (j : Fin 4) (pos : ℕ) :=
  if h : pos < xs.length then
    v (Fin.natAdd (WhirLookupRetry.width xs) (finProdFinEquiv ((j,⟨pos,h⟩) : Fin 4 × Fin xs.length)))
  else 0

variable (w : World)
theorem retries (xs : Input) (f : ℕ) :
    retry xs (scan pr f xs (plan xs) w).run.1 = WhirLookupRetry.replay pr xs w f := by
  unfold retry WhirLookupRetry.replay
  congr 1
  funext i
  rw [coordinate,coordinate,plan,Fin.append_left]

def Scanned (xs : Input) (v : View (width xs)) :=
  ∃ N, ∀ f ≥ N, (scan pr f xs (plan xs) w).run.1 = v

variable {xs pre post : Input} {log : List Observation} {v : View (width xs)}

theorem earlier {j : Fin 4} {pos : ℕ} {z : K} (st : Scanned pr w xs v)
    (done : At pr w log pre post (tag j) pos z) (sub : xs <+: post)
    (len : pos + stride pr (tag j) ≤ xs.length) :
    read xs v j pos = z := by
  obtain ⟨u,y,_,tail,rfl,h⟩ := done
  have sy : y <+: xs := by
    have le : y.length ≤ xs.length := by rw [(receipt h).1]; exact len
    have eq := WhirGkrSchedule.take tail
    have tq := WhirGkrSchedule.take sub
    exact ⟨xs.drop y.length,by
      have ey : xs.take y.length = y := by
        rw [← tq,List.take_take,min_eq_left le,eq]
      exact (congrArg (· ++ xs.drop y.length) ey.symm).trans (List.take_append_drop _ _)⟩
  obtain ⟨_,_,M,s,eq,hz,_⟩ := record h rfl sy
  obtain ⟨N,hn⟩ := st
  have lt : u.length < xs.length := lt_of_lt_of_le (Nat.lt_add_of_pos_right (stride_pos _ _)) len
  rw [← hn (max N M) (le_max_left _ _),read,dite_eq_left lt,coordinate]
  simp only [plan,Fin.append_right,Equiv.symm_apply_apply]
  unfold readOne
  rw [ite_eq_left (show WhirPriorScalars.stop pr ⟨tag j,u.length⟩ ≤ xs.length from len)]
  simp only [ObservationReplay.run_bind,CanonicalTranscriptSampler.run_pure]
  rw [WhirRowReplay.collect_done pr (tag j) (max N M) (le_max_right _ _) (pre := xs.take u.length) eq]
  exact hz.symm

def topSize (n : ℕ) :=
  17 + WhirLookupTop.tag.length +
    ((ordinal n).length + n*132 + (ordinal n).length +
      (n*33 + ((ordinal n).length + n*33 + (ordinal n).length + n*33)))

theorem size (t : Top n) : (frame t).length = topSize n := by
  simp only [frame,WhirLookupTop.header,WhirLookupTop.tail,TranscriptFrame.encode_length,
    List.length_append,array_len four four_size,array_len scalar scalar_size,topSize]

def top (n : ℕ) (ys : Input) :=
  fun i : Fin n => readFour (chunk 132 i.val ((ys.drop (17 + WhirLookupTop.tag.length + (ordinal n).length)).take (n*132)))

theorem evals (t : Top n) (rest : Input) :
    top n (frame t ++ rest) = t.evals := by
  let payload := WhirLookupTop.header t ++
    (WhirMultiProof.array scalar t.sums ++ WhirLookupTop.tail t)
  let head : Input := ⟨1,by decide⟩ :: (TranscriptFrame.sized WhirLookupTop.tag ++
    TranscriptFrame.littleEndian 8 payload.length ++ ordinal n)
  have h : head.length = 17 + WhirLookupTop.tag.length + (ordinal n).length := by
    simp only [head,TranscriptFrame.sized,List.length_cons,List.length_append,TranscriptFrame.littleEndian_length]
    omega
  obtain ⟨suffix,eq⟩ : ∃ suffix, frame t ++ rest = head ++ (WhirMultiProof.array four t.evals ++ suffix) := by
    refine ⟨ordinal n ++ WhirMultiProof.array scalar t.sums ++ WhirLookupTop.tail t ++ rest,?_⟩
    simp only [frame,TranscriptFrame.encode,TranscriptFrame.sized,head,payload,WhirLookupTop.header,
      List.cons_append,List.append_assoc]
    rfl
  funext i
  rw [top,eq,← h,List.drop_left]
  have cut : (WhirMultiProof.array four t.evals ++ suffix).take (n*132) =
      WhirMultiProof.array four t.evals := by
    rw [← array_len four four_size t.evals,List.take_left]
  rw [cut,WhirGateWire.chunk_array four four_size,WhirGateWire.read_four]

variable (p : Parent)
def initial (s : Setup) (ys : Input) (v : View (width ys)) :=
  WhirLookupRetry.decode pr (retry ys v) ys.length _ (rows s.keys) (startPos pr p)

def base (s : Setup) (ys : Input) (v : View (width ys)) :=
  (initial pr p s ys v).1 + topSize (slots s.keys)

def build (seed : Chain s n m) (ys : Input) (v : View (width ys)) : Chain s n m :=
  let first := initial pr p s ys v
  let start := base pr p s ys v
  let t := { seed.stage.top with evals := top _ (ys.drop first.1) }
  { seed with
    stage := {seed.stage with top := t, draws := first.2}
    mu := read ys v 0 start
    zk := read ys v 1 (maskAt pr start s)
    layers := fun j => {
      alpha := read ys v 2 (beginAt pr s start j.val)
      poly := fun i => WhirGateWire.message (ys.take (rhoAt pr s start j.val i.val))
      rho := fun i => read ys v 3 (rhoAt pr s start j.val i.val)
      children := childrenAt s (ys.take (muAt pr s start (j.val+1)))
      mu := read ys v 0 (muAt pr s start (j.val+1)) } }

variable (c : Chain s n m) (first : Input)
def head := first ++ frame c.stage.top

structure Path (log : List Observation) (post : Input) : Prop where
  tables : ∃ fuel attempts, Passed w log
    (challenges pr fuel attempts _ (rows s.keys) (child pr p w).input) (first,c.stage.draws)
  time : Timeline pr w log (head c first) post c

structure Prefix (log : List Observation) (post xs : Input) (v : View (width xs)) : Prop where
  path : Path pr w p c first log post
  lo : head c first <+: xs
  hi : xs <+: post
  st : Scanned pr w xs v

variable {pr w p c first}
theorem origin (h : Prefix pr w p c first log post xs v) :
    initial pr p s xs v = (first.length,c.stage.draws) := by
  obtain ⟨fuel,attempts,done⟩ := h.path.tables
  obtain ⟨N,replay⟩ := (decoded pr fuel done).2.2 xs ((List.prefix_append _ _).trans h.lo)
  obtain ⟨M,st⟩ := h.st
  rw [initial,← start_eq pr p w,← st (max M N) (le_max_left _ _),retries]
  exact replay _ (le_max_right _ _)

theorem length (h : Prefix pr w p c first log post xs v) :
    base pr p s xs v = (head c first).length := by
  rw [base,origin h,head,List.length_append,size]

theorem top_evals (h : Prefix pr w p c first log post xs v) (seed : Chain s n m) :
    (build pr p seed xs v).stage.top.evals = c.stage.top.evals := by
  change top _ (xs.drop (initial pr p s xs v).1) = _
  rw [origin h]
  obtain ⟨rest,eq⟩ := h.lo
  rw [← eq,head,List.append_assoc,List.drop_left,evals]


open WhirGkrTerminal (coordinates inputs)
open WhirGkrSchedule (later last)
variable (h : Prefix pr w p c first log post xs v) (seed : Chain s n m)

include h
theorem slice {pos : ℕ} (le : pos ≤ xs.length) :
    xs.take pos = post.take pos := by
  have sub := h.hi
  obtain ⟨rest,eq⟩ := sub
  rw [← eq,List.take_append_of_le_length le]

theorem previous (k : ℕ) (lim : k ≤ s.layers)
    (le : muAt pr s (head c first).length k ≤ xs.length) :
    inputs (build pr p seed xs v) k lim = inputs c k lim := by
  cases k with
  | zero =>
    funext i l
    simp only [inputs,WhirTopFraction.cells,top_evals h seed]
  | succ k =>
    let j : Index s := ⟨k,lim⟩
    have eq : ((build pr p seed xs v).layers j).children = (c.layers j).children := by
      change childrenAt s (xs.take (muAt pr s (base pr p s xs v) (k+1))) = _
      rw [length h,slice h le]
      exact h.path.time.children j
    funext i l
    change WhirGkrLayout.child (build pr p seed xs v) j i l = WhirGkrLayout.child c j i l
    rw [WhirGkrLayout.child,WhirGkrLayout.child,eq]

theorem rhos (j : Index s) (i : Fin (j.val+1))
    (le : rhoAt pr s (head c first).length j.val i.val + stride pr rhoTag ≤ xs.length) :
    ((build pr p seed xs v).layers j).rho i = (c.layers j).rho i := by
  change read xs v 3 (rhoAt pr s (base pr p s xs v) j.val i.val) = _
  rw [length h]
  exact earlier pr w (j := 3) h.st (h.path.time.rho j i) h.hi le

theorem tail (k : ℕ) (lim : k ≤ s.layers)
    (le : muAt pr s (head c first).length k ≤ xs.length) :
    (fun i : Fin k => coordinates (build pr p seed xs v) k lim i.succ) =
    (fun i : Fin k => coordinates c k lim i.succ) := by
  funext i
  cases k with
  | zero => exact Fin.elim0 i
  | succ k => exact rhos h seed ⟨k,lim⟩ i ((last pr _ _ _ _ (Nat.le_of_lt_succ i.isLt)).trans le)

theorem coords (j : Index s) (le : beginAt pr s (head c first).length j.val ≤ xs.length) :
    coordinates (build pr p seed xs v) j.val j.isLt.le = coordinates c j.val j.isLt.le := by
  have done := (later pr _ _ j.val).trans le
  have rest := tail h seed j.val j.isLt.le ((Nat.le_add_right _ _).trans done)
  funext i
  cases i using Fin.cases with
  | succ i => exact congrFun rest i
  | zero =>
    rcases j with ⟨_|j,hj⟩
    · change read xs v 0 (base pr p s xs v) = _
      rw [length h]
      exact earlier pr w (j := 0) h.st h.path.time.first h.hi done
    · change read xs v 0 (muAt pr s (base pr p s xs v) (j+1)) = _
      rw [length h]
      exact earlier pr w (j := 0) h.st (h.path.time.mu ⟨j,by omega⟩) h.hi done

theorem batch (j : Index s) (i : Fin (j.val+1))
    (le : rhoAt pr s (head c first).length j.val i.val ≤ xs.length) :
    ((build pr p seed xs v).layers j).alpha = (c.layers j).alpha ∧
    (build pr p seed xs v).zk = c.zk ∧
    ((build pr p seed xs v).layers j).poly i = (c.layers j).poly i ∧
    WhirGateTransfer.Matches i ((build pr p seed xs v).layers j).rho (c.layers j).rho := by
  have alpha := (WhirGkrSchedule.first pr _ _ _ _).trans le
  have zk := (WhirGkrSchedule.batches pr (head c first).length s).monotone (Nat.zero_le j.val)
  refine ⟨?_,?_,?_,?_⟩
  · change read xs v 2 (beginAt pr s (base pr p s xs v) j.val) = _
    rw [length h]
    exact earlier pr w (j := 2) h.st (h.path.time.alpha j) h.hi alpha
  · change read xs v 1 (maskAt pr (base pr p s xs v) s) = _
    rw [length h]
    exact earlier pr w (j := 1) h.st h.path.time.mask h.hi
      (zk.trans ((Nat.le_add_right _ _).trans alpha))
  · change WhirGateWire.message (xs.take (rhoAt pr s (base pr p s xs v) j.val i.val)) = _
    rw [length h,slice h le]
    exact h.path.time.poly j i
  · exact fun l lt => rhos h seed j l ((WhirGkrSchedule.earlier pr _ _ _ _ _ lt).trans le)


open WhirGkrTrials (Test muTest alphaTest rhoTest)
open WhirGkrRewind (Level sent truth report foldedAt oracle actual rhoBad)
open WhirGkrSchedule (address Round)
open WhirGkrTree (leaf)
open WhirGkrTerminal (Data)
open WhirLiftSource (Tables)
open WhirOtp (Memory)

variable (a : Memory) (d : Data s) (t : Tables d)
theorem leaves : leaf (build pr p seed xs v) d t = leaf c d t := by
  have eq : (build pr p seed xs v).stage.draws = c.stage.draws :=
    congrArg Prod.snd (origin h)
  unfold leaf
  simp only [WhirGkrTerminal.expected,WhirGkrTerminal.challenge,eq]

omit h in
theorem tests {D : ℕ} {x y : Test D} (eq : x.bad = y.bad) : x = y := by
  cases x
  cases y
  congr

theorem mu (k : ℕ) (lim : k ≤ s.layers) (le : muAt pr s (head c first).length k ≤ xs.length) :
    muTest (build pr p seed xs v) a (leaf (build pr p seed xs v) d t) k lim =
      muTest c a (leaf c d t) k lim := by
  apply tests
  have eq : truth (build pr p seed xs v) k lim = truth c k lim := by
    funext T u
    exact congrArg (WhirGkrRewind.halves T u) (tail h seed k lim le)
  simp only [muTest,leaves h seed d t,eq]
  unfold sent
  rw [previous h seed k lim le]

theorem alpha (j : Index s) {D : ℕ} (bound : slots s.keys * 2 ≤ D)
    (le : beginAt pr s (head c first).length j.val ≤ xs.length) :
    alphaTest (build pr p seed xs v) a (leaf (build pr p seed xs v) d t) bound j =
      alphaTest c a (leaf c d t) bound j := by
  have sub := (Nat.le_add_right _ _).trans ((later pr _ _ _).trans le)
  apply tests
  simp only [alphaTest,report,leaves h seed d t,coords h seed j le]
  unfold foldedAt sent
  rw [previous h seed j.val j.isLt.le sub,coords h seed j le]

theorem rho (j : Index s) (i : Fin (j.val+1))
    (le : rhoAt pr s (head c first).length j.val i.val ≤ xs.length) :
    rhoTest (build pr p seed xs v) a (leaf (build pr p seed xs v) d t) j i =
      rhoTest c a (leaf c d t) j i := by
  have sub := (Nat.le_add_right _ _).trans ((WhirGkrSchedule.first pr _ _ _ _).trans le)
  obtain ⟨ha,hz,hp,hr⟩ := batch h seed j i le
  have eq (T : Level s (j.val+1+1)) : oracle (build pr p seed xs v) j a T = oracle c j a T := by
    funext x
    simp only [oracle,actual,WhirGkrLayer.weightP,WhirGkrLayer.weightQ,ha,hz,
      ← WhirGkrTerminal.layer_point,coords h seed j sub]
  apply tests
  simp only [rhoTest,rhoBad,leaves h seed d t,eq,hp,WhirGateTransfer.beforeZ hr]

end
end FormalProof4FHE.HasteBoots.WhirGkrTape
