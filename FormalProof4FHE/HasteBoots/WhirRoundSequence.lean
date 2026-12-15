module
public import FormalProof4FHE.HasteBoots.WhirSequentialQueries

@[expose] public section
/-! Sequential WHIR grinding and coset requests on one shared tape.
The auxiliary total execution appends zero if a search fails. The
stopping execution returns no result on that branch. -/
namespace FormalProof4FHE.HasteBoots.WhirRoundSequence
open InputIndexedOracle NativeTranscript MeasureTheory
open WhirGroundQueries (answer mine)
open WhirLifetimeSearch (path)
open WhirPriorQueries (Result done)
open WhirJointQueries (afterNonce queryInput seedPhase)
open WhirSharedMachine (shared)
open WhirMerkleCache (keys keyOf)
open WhirSequentialQueries (Steps program seedKey seed_length)
open OracleProgram (Program run)
open NativeRootMessage (Digest)
open scoped Classical
noncomputable section

abbrev History := List (List ℕ)

structure State where
  tr : Transcript
  draws : History
  complete : Prop
  agree : Prop

structure Round where
  b : ℕ
  grind : b = 17 ∨ b = 18
  bits : ℕ
  fits : bits ≤ 64
  count : ℕ
  before : State → Steps
  good : State → Result → Finset (Fin (2^bits))

def fuel (c : Round) := 2^c.b * 385

variable {A B : Type}

theorem value (p : Program A) (f : A → Program B) (w : World) :
    answer (OracleProgram.bind p f) w = answer (f (answer p w)) w := by
  unfold answer
  rw [OracleProgram.run_bind,ObservationReplay.run_bind]

theorem trace (p : Program A) (f : A → Program B) (w : World) :
    path (OracleProgram.bind p f) w = path p w ++ path (f (answer p w)) w := by
  unfold path
  rw [OracleProgram.run_bind,ObservationReplay.run_bind]
  rfl

theorem key_split (p : Program A) (f : A → Program B) (w : World) (x : Input) :
    x ∈ keys (path (OracleProgram.bind p f) w) ↔
      x ∈ keys (path p w) ∨ x ∈ keys (path (f (answer p w)) w) := by
  rw [trace,keys,List.filterMap_append,List.mem_append]
  rfl

def retain (p : Program A) (f : A → Program B) :=
  OracleProgram.bind p fun a => OracleProgram.bind (f a) fun b => .pure (a,b)

theorem retained (p : Program A) (f : A → Program B) (w : World) :
    answer (retain p f) w = (answer p w,answer (f (answer p w)) w) := by
  rw [retain,value,value]
  rfl

theorem retained_keys (p : Program A) (f : A → Program B) (w : World) (x : Input) :
    x ∈ keys (path (retain p f) w) ↔
      x ∈ keys (path p w) ∨ x ∈ keys (path (f (answer p w)) w) := by
  rw [retain,key_split,key_split]
  exact or_congr_right (or_iff_left (List.not_mem_nil (a := x)))

variable (c : Round) (p : Program State)

def prepare (s : State) := program (c.before s) s.tr

def grinding (s : State) :=
  OracleProgram.bind (prepare c s) fun tr => mine c.b tr (fuel c)

def prefixRun := retain p (grinding c)

def label := utf8 "WHIR coset queries v1"

def read (a : Result) :=
  NativeTranscriptProgram.challengeBytes (afterNonce a.1 (a.2.getD 0)) label (c.count * 8)

def advance (s : State) (a : Result) (reply : Input × Transcript) : State :=
  let js := NativeIndexRequest.ordered (2^c.bits) c.count reply.1
  ⟨reply.2,s.draws ++ [js],s.complete ∧ done a,
    s.agree ∧ ∀ j ∈ js.mergeSort.dedup, j ∈ (c.good s a).image Fin.val⟩

def finish (z : State × Result) : Program State :=
  OracleProgram.bind (read c z.2) fun reply => .pure (advance c z.1 z.2 reply)

def extend := OracleProgram.bind (prefixRun c p) (finish c)

def initial (protocol : Input) (profile : Digest) : State :=
  ⟨NativeTranscript.new protocol profile,[],True,True⟩

inductive Schedule where
  | begin (protocol : Input) (profile : Digest)
  | add (past : Schedule) (round : Round)

def total : Schedule → Program State
  | .begin protocol profile => .pure (initial protocol profile)
  | .add past r => extend r (total past)

def attempt (s : State) : Program (Option State) :=
  OracleProgram.bind (grinding c s) fun a =>
    if done a then OracleProgram.bind (finish c (s,a)) (fun u => .pure (some u)) else .pure none

def stopped : Schedule → Program (Option State)
  | .begin protocol profile => .pure (some (initial protocol profile))
  | .add past r => OracleProgram.bind (stopped past) fun prev =>
      match prev with
      | none => .pure none
      | some s => attempt r s

theorem prefix_value (w : World) :
    answer (prefixRun c p) w = (answer p w,answer (grinding c (answer p w)) w) :=
  retained _ _ _

theorem extended (w : World) :
    answer (extend c p) w =
      let z := answer (prefixRun c p) w
      advance c z.1 z.2 (answer (read c z.2) w) := by
  rw [extend,value,finish,value]
  rfl

/-- No lower bound on old key lengths is needed. This includes earlier
51-byte grinding keys and permits seed collisions across rounds. -/
def Bounded := ∀ w, 51 < (answer p w).tr.input.length ∧ ∀ x ∈ keys (path p w),
  x.length < (answer p w).tr.input.length + 41

def key (z : State × Result) := queryInput z.2.1 (z.2.2.getD 0) c.count

theorem grind_keys (tr : Transcript) (w : World) (x : Input)
    (m : x ∈ keys (path (mine c.b tr (fuel c)) w)) :
    x.length = tr.input.length + 41 ∨ x.length = 51 := by
  rw [WhirGroundQueries.trace_eq,keys,List.filterMap_append,List.mem_append] at m
  rcases m with h | h
  · rw [← keys,WhirGroundQueries.seed_keys,List.mem_singleton] at h
    exact .inl ((congrArg List.length h).trans (seed_length tr))
  obtain ⟨j,eq⟩ := (WhirGroundQueries.found c.b (seedPhase tr w).run.1 (fuel c) 0 w).2.2 _ h
  rw [eq]
  exact .inr (WhirSharedShake.short _ (challenge_length _ _ _ _) (WhirGroundQueries.nonce j))

theorem prefix_limits (h : Bounded p) (w : World) :
    let x := key c (answer (prefixRun c p) w)
    51 < x.length ∧ ∀ y ∈ keys (path (prefixRun c p) w), y.length ≤ x.length ∧ y ≠ x := by
  let s := answer p w
  let tr := answer (prepare c s) w
  let m := mine c.b tr (fuel c)
  let n := (answer m w).2.getD 0
  let x := queryInput (answer m w).1 n c.count
  have old := h w
  have lim := WhirSequentialQueries.limits (c.before s) s.tr w
  have grows : s.tr.input.length ≤ tr.input.length := lim.1
  have later : tr.input.length + 41 ≤ x.length := by
    unfold x m
    rw [WhirGroundQueries.answer_eq]
    exact WhirSequentialQueries.later tr w n c.count
  have long : 51 < x.length := old.1.trans_le (grows.trans (le_trans (Nat.le_add_right _ _) later))
  rw [prefix_value,grinding,value]
  refine ⟨long,?_⟩
  intro y hy
  rw [prefixRun,retained_keys,grinding,key_split] at hy
  rcases hy with a | a | a
  · have lt := ((old.2 y a).trans_le (Nat.add_le_add_right grows 41)).trans_le later
    exact ⟨lt.le,fun eq => lt.ne (congrArg List.length eq)⟩
  · have lt := (lim.2 y a).2.trans_le later
    exact ⟨lt.le,fun eq => lt.ne (congrArg List.length eq)⟩
  have ne : y ≠ x := fun eq =>
    WhirGroundQueries.unused c.b tr (fuel c) c.count w n (show x ∈ keys (path m w) from eq ▸ a)
  refine ⟨?_,ne⟩
  rcases grind_keys c tr w y a with e|e
  · exact e.le.trans later
  exact e.le.trans long.le

theorem finish_limits (z : State × Result) (w : World) :
    (key c z).length ≤ (answer (finish c z) w).tr.input.length ∧
    ∀ y ∈ keys (path (finish c z) w), y = key c z := by
  rw [finish,value]
  constructor
  · let tr := afterNonce z.2.1 (z.2.2.getD 0)
    change (requestInput tr label (c.count*8)).length ≤
      (challengeBytes (shared w) tr label (c.count*8)).run.1.2.input.length
    rw [challenge_state,List.length_append]
    exact Nat.le_add_right _ _
  intro y hy
  rw [key_split] at hy
  rcases hy with m | m
  · unfold path read at m
    rw [NativeTranscriptProgram.run_challengeBytes,challenge_observations] at m
    obtain ⟨o,ho,eq⟩ := List.mem_filterMap.mp m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl | rfl
    · simp [keyOf] at eq
    simp only [keyOf] at eq
    split at eq
    next => exact (Option.some.inj eq).symm
    next => contradiction
  exact (List.not_mem_nil m).elim

theorem extend_bounded (h : Bounded p) : Bounded (extend c p) := by
  intro w
  have prior := prefix_limits c p h w
  have later := finish_limits c (answer (prefixRun c p) w) w
  rw [extend,value]
  refine ⟨prior.1.trans_le later.1,?_⟩
  intro y hy
  rw [key_split] at hy
  apply lt_of_le_of_lt _ (Nat.lt_add_of_pos_right (by decide))
  rcases hy with m | m
  · exact (prior.2 y m).1.trans later.1
  rw [later.2 y m]
  exact later.1

theorem bounded (plan : Schedule) : Bounded (total plan) := by
  induction plan with
  | begin protocol profile =>
    intro w
    exact ⟨WhirSharedShake.new_long _ _,fun _ m => (List.not_mem_nil m).elim⟩
  | add plan r ih => exact extend_bounded r _ ih

theorem fresh (plan : Schedule) (w : World) :
    key c (answer (prefixRun c (total plan)) w) ∉ keys (path (prefixRun c (total plan)) w) :=
  fun h => (prefix_limits c _ (bounded plan) w).2 _ h |>.2 rfl

end
end FormalProof4FHE.HasteBoots.WhirRoundSequence
