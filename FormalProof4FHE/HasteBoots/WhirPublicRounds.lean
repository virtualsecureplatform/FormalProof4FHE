module
public import FormalProof4FHE.HasteBoots.WhirFinalWeights

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirPublicRounds
open WhirGoldFour (K)
open WhirMultiProof (Quartic array array_len extValue)
open WhirGateWire (scalar scalar_size ordinal chunk tailBytes payload chunk_array readScalar read_scalar)
open WhirAgreement (Cube reduce)
open WhirCandidateLedger (Slot)
open WhirSharedSumcheck (State Shift folds Trace boolean alphaTag gammaTag)
open WhirOodBinding (Root row put Config Edge Ticket ShiftTrace BlockTrace coverage pointTag)
open WhirFoldTransfer (Frame Draws vertices)
open WhirCosetEvaluation (inverses)
open WhirOpeningRows (Execution Pow constraints)
open WhirPriorScalars (View Ready)
open WhirSharedMachine (history shared)
open NativeTranscript InputIndexedOracle
noncomputable section

abbrev Poly := Fin 3 → Quartic
def values (p : Poly) := fun j => extValue (p j)
def tag := utf8 "WHIR sumcheck poly v1"
def frame (round j : ℕ) (p : Poly) :=
  TranscriptFrame.encode ⟨1,tag,(ordinal round ++ ordinal j) ++ array scalar p⟩
def message (xs : Input) := fun j : Fin 3 =>
  extValue (readScalar (chunk 33 j.val (tailBytes 99 xs)))

theorem decode (pre : Input) (round j : ℕ) (p : Poly) :
    message (pre ++ frame round j p) = values p := by
  have h := payload pre tag (ordinal round ++ ordinal j) (array scalar p)
  have len : (array scalar p).length = 99 := array_len scalar scalar_size p
  rw [len] at h
  funext i
  rw [message,frame,h,chunk_array scalar scalar_size,read_scalar,values]

structure Replay (b n : ℕ) where
  src : Root n
  past : List K
  current : State K
  pending : Frame (2^b)

variable {b k d t g : ℕ} (c : Config b k d t g)
    (reader : Input → View c.r → Replay b (d+k)) (u : World) (log : List Observation)
    (round : ℕ) (src : Root (d+k))

def states (i : Slot) (pre : Input) (v : View c.r) :=
  let a := reader pre v
  put a.current (folds a.past (row a.src i))

def Loop : (h : ℕ) → (Cube h → Fin (2^b) → K) → (Fin h → K) →
    List K → Input → State K → Input → State K → Prop
  | 0, _, _, _, pre, s, last, e => pre = last ∧ s = e
  | h+1, f, α, past, pre, s, last, e =>
    ∃ (p : Poly) (post : Input) (v : View c.r),
      let key := pre ++ frame round past.length p
      Ready c.profile key c.plan u v ∧ reader key v = ⟨src,past,s,⟨h,f⟩⟩ ∧
      boolean (values p) = s.sigma ∧
      WhirGamma.completed c.profile alphaTag key post (α 0) (shared u) log ∧
      Loop h (reduce f (α 0)) (Fin.tail α) (past ++ [α 0]) post (s.next (values p) (α 0)) last e

theorem replay (h : ℕ) (f : Cube h → Fin (2^b) → K) (α : Fin h → K)
    (past : List K) (pre : Input) (s : State K) (last : Input) (e : State K)
    (size : s.size = 2^(d+h)) (run : Loop c reader u log round src h f α past pre s last e) :
    e.size = 2^d ∧ e.weight = folds (List.ofFn α) s.weight ∧
    Draws c.profile c.plan (fun key v => (reader key v).pending) u log h f α ∧
    ∀ i, Trace c.profile c.plan (states c reader i) message u log (List.ofFn α)
      pre (put s (folds past (row src i))) last
      (put e (folds (past ++ List.ofFn α) (row src i))) := by
  induction h generalizing past pre s with
  | zero =>
    rw [Loop] at run
    obtain ⟨rfl,rfl⟩ := run
    simp only [List.ofFn_zero,List.append_nil,folds,Draws,Trace,size,and_self,forall_const,Nat.add_zero]
  | succ h ih =>
    rw [Loop] at run
    obtain ⟨p,post,v,ready,read,check,got,tail⟩ := run
    rw [← Nat.add_assoc,pow_succ] at size
    have half : s.size / 2 = 2^(d+h) := by omega
    obtain ⟨len,wt,draws,tr⟩ := ih _ _ _ _ (s.next (values p) (α 0)) half tail
    rw [List.ofFn_succ]
    refine ⟨len,wt,⟨_,post,v,ready,congrArg Replay.pending read,got,draws⟩,?_⟩
    intro i
    rw [Trace]
    refine ⟨frame round past.length p,post,v,ready,?_,?_,?_,got,?_⟩
    · simp only [states,read]
    · change 2 * (s.size / 2) = s.size
      omega
    · rw [decode]
      exact check
    · rw [decode]
      have r := tr i
      rw [List.append_assoc,List.singleton_append,WhirFinalWeights.joined past [α 0]] at r
      exact r

variable {S R : Type} {q : ℕ} (step : S → OracleMachine.Command S R) (start : S)

def Block (word : Fin (2^b) → WhirCosetFold.Block K k) (α : Fin k → K) (s e : State K) :=
  ∃ reader pre last, c.states = states c reader ∧ c.msg = message ∧
    c.read = (fun key v => (reader key v).pending) ∧
    Loop c reader u log round (c.src word) k (vertices (inverses c.w k) word) α [] pre s last e

theorem block_ok (word : Fin (2^b) → WhirCosetFold.Block K k) (α : Fin k → K) (s e : State K)
    (size : s.size = 2^(d+k))
    (run : Block c u (history step q start u).2 round word α s e) :
    BlockTrace step start q c.profile c.plan c.states c.msg u (c.src word) α s e ∧
    Draws c.profile c.plan c.read u (history step q start u).2 k
      (vertices (inverses c.w k) word) α ∧ e.weight = folds (List.ofFn α) s.weight := by
  obtain ⟨r,pre,last,hs,hm,hr,h⟩ := run
  obtain ⟨len,wt,draws,tr⟩ := replay c r _ _ round _ k _ α [] pre s last e size h
  rw [hs,hm,hr]
  exact ⟨⟨len,fun i _ => ⟨pre,last,tr i⟩⟩,draws,wt⟩

variable (edge : Edge S R q b k d t g)

def shifts (read : Input → View edge.r → Root d × Shift) (i : Slot)
    (pre : Input) (v : View edge.r) :=
  let a := read pre v
  {a.2 with base := put a.2.base (row a.1 i)}

structure Public (a : Ticket edge.r b k) (s e : State K)
    (response : Fin (2^b) → K) (gamma : K) : Prop where
  pow : Pow a u g
  ready : Ready edge.profile a.pre edge.plan u a.view
  point : ∃ post, WhirGamma.completed edge.profile pointTag a.pre post a.z (shared u)
    (history step q start u).2
  covered : coverage step start q edge.dst edge.pick t a u
  sums : Block edge.toConfig u (history step q start u).2 round a.word a.alpha s e
  shift : ∃ read pre post v, edge.shifts = shifts edge read ∧ Ready edge.profile pre edge.plan u v ∧
    read pre v = (edge.dst a.pre a.view,constraints edge.w a u t d response e) ∧
    WhirGamma.completed edge.profile gammaTag pre post gamma (shared u) (history step q start u).2

open WhirFinalWeights (save)
open WhirOpeningRows (destination)

theorem execute (a : Ticket edge.r b k) (s e : State K)
    (response : Fin (2^b) → K) (gamma : K) (size : s.size = 2^(d+k)) (limit : t ≤ 106)
    (run : Public u round step start edge a s e response gamma) :
    let dst := destination u t edge a e response gamma
    let saved := save (constraints edge.w a u t d response e) gamma
    Execution u t step start edge a s e response gamma ∧ dst.state.size = 2^d ∧
      dst.state.weight = saved.apply d (folds (List.ofFn a.alpha) s.weight) := by
  obtain ⟨trace,draws,wt⟩ := block_ok edge.toConfig u round step start a.word a.alpha s e size run.sums
  refine ⟨⟨run.pow,run.ready,run.point,run.covered,draws,trace,?_⟩,trace.1,?_⟩
  · intro i dst _
    obtain ⟨read,pre,post,v,hs,ready,eq,done⟩ := run.shift
    refine ⟨pre,post,v,ready,?_,done,?_⟩
    · rw [hs,shifts,eq]
      rfl
    · exact Nat.succ_le_succ limit
  · rw [← wt]
    exact WhirFinalWeights.next _ _

end
end FormalProof4FHE.HasteBoots.WhirPublicRounds
