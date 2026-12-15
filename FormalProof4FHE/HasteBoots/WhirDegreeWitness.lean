module
public import FormalProof4FHE.HasteBoots.WhirInputDegree

@[expose] public section
/-! Sharpness of the per-input degree test. The construction witnesses
a combinatorial charge, without asserting any failure of extraction. -/
namespace FormalProof4FHE.HasteBoots.WhirDegreeWitness
open InputIndexedOracle NativeTranscript
open WhirInputDegree (coords conflict within)
open WhirLogSelection (Case Trace seen)
open WhirSharedMachine (shared)
open WhirSelectionBias (force)
open WhirPreludeCases (logs tape)
open WhirLifetimeSearch (prefixAt output path)
open WhirMerkleCache (keys)
open OracleMachine (Command take)
open OracleProgram (run)
open scoped Classical
noncomputable section

inductive State (s : Finset Case) where
  | initial
  | more
  | idle
  | delay
  | result (c : ↥s)

variable (s : Finset Case) (x : Input) (v : World)

def pos : Coordinate → ℕ
  | .inl (_,i) => i
  | .inr (_,i) => i.val

def width := (coords s).sup pos + 1

theorem early {c : ↥s} {r : Trace} (m : r ∈ logs (c.val.withMode true).verifier)
    {j : ℕ} (hit : Sum.inl (x,j) ∈ seen r) : j < width s :=
  Nat.lt_succ_of_le (Finset.le_sup (f := pos)
    (Finset.mem_biUnion.mpr ⟨c.val,c.property,Finset.mem_biUnion.mpr ⟨r,m,hit⟩⟩ :
      Sum.inl (x,j) ∈ coords s))

abbrev index := Fintype.equivFin ↥s

def code (c : ↥s) : Input :=
  List.ofFn fun i => if i = index s c then (1 : Byte) else 0

theorem injective : Function.Injective (code s) := by
  intro c d h
  have eq := congrFun (List.ofFn_inj.mp h) (index s c)
  by_contra ne
  have diff := (index s).injective.ne ne
  simp [diff] at eq

def decode (xs : Input) : State s :=
  if h : ∃ c, code s c = xs then .result h.choose else .delay

theorem decoded (c : ↥s) : decode s (code s c) = .result c := by
  have h : ∃ d, code s d = code s c := ⟨c,rfl⟩
  rw [decode,dite_eq_left h,injective s h.choose_spec]

def finish : State s :=
  if h : s.Nonempty then .result ⟨h.choose,h.choose_spec⟩ else .idle

/-- The second read starts beyond every coordinate in an accepting log. -/
def step : State s → Command (State s) Case
  | .initial => .read x 0 (width s) fun xs =>
      if xs = bytes (shared v) x 0 (width s) then .idle else .more
  | .more => .read x (width s) (Fintype.card ↥s) (decode s)
  | .idle => .start x .delay
  | .delay => .start x (finish s)
  | .result c => .done c.val

def back (c : ↥s) : World
  | .inl (y,j) => if y = x ∧ width s ≤ j then
      (if j = width s + (index s c).val then 1 else 0) else v (.inl (y,j))
  | .inr i => v (.inr i)

theorem prefix_same (c : ↥s) :
    bytes (shared (back s x v c)) x 0 (width s) = bytes (shared v) x 0 (width s) := by
  unfold bytes
  apply congrArg List.ofFn
  funext i
  simp [block,shake,shared,back,not_le_of_gt i.isLt]

theorem prefix_diff (c : ↥s) {r : Trace} (m : r ∈ logs (c.val.withMode true).verifier)
    {j : ℕ} (hit : Sum.inl (x,j) ∈ seen r) (ne : v (.inl (x,j)) ≠ tape r (.inl (x,j))) :
    bytes (shared (force r (back s x v c))) x 0 (width s) ≠
      bytes (shared v) x 0 (width s) := by
  intro eq
  have h := congrFun (List.ofFn_inj.mp eq) ⟨j,early s x (c := c) m hit⟩
  exact ne (by simpa only [block,shake,shared,Nat.zero_add,force,ite_eq_left hit] using h.symm)

theorem suffix (c : ↥s) {r : Trace} (m : r ∈ logs (c.val.withMode true).verifier) :
    bytes (shared (force r (back s x v c))) x (width s) (Fintype.card ↥s) = code s c := by
  unfold bytes code
  apply congrArg List.ofFn
  funext i
  have fresh : Sum.inl (x,width s + i.val) ∉ seen r :=
    fun h => (Nat.not_lt_of_le (Nat.le_add_right _ _)) (early s x (c := c) m h)
  simp [block,shake,shared,force,fresh,back,Fin.val_inj]

def actual : Trace := [.output x 0 (bytes (shared v) x 0 (width s)),.start x]

theorem actual_run (w : World)
    (h : bytes (shared w) x 0 (width s) = bytes (shared v) x 0 (width s)) :
    (run (prefixAt (step s x v) .initial 2) (shared w)).run =
      (.inl .delay,actual s x v) := by
  simp only [prefixAt,take,step,run,ObservationReplay.run_bind,ObservationReplay.read,
    WriterT.run_mk,h,ite_true]
  rfl

theorem forced (c : ↥s) {r : Trace} (m : r ∈ logs (c.val.withMode true).verifier)
    {j : ℕ} (hit : Sum.inl (x,j) ∈ seen r) (ne : v (.inl (x,j)) ≠ tape r (.inl (x,j))) :
    output (step s x v) .initial 2 (force r (back s x v c)) = .inr c.val := by
  have h := prefix_diff s x v c m hit ne
  let w := force r (back s x v c)
  change output (step s x v)
    (if bytes (shared w) x 0 (width s) = bytes (shared v) x 0 (width s) then .idle else .more)
    1 w = _
  rw [ite_eq_right h]
  change output (step s x v) (decode s (bytes (shared w) x (width s) (Fintype.card ↥s))) 0 w = _
  rw [show bytes (shared w) x (width s) (Fintype.card ↥s) = code s c from suffix s x v c m,decoded]
  rfl

theorem finishes (ne : s.Nonempty) (w : World) :
    ∃ c ∈ s, output (step s x v) .initial 3 w = .inr c := by
  change ∃ c ∈ s, output (step s x v)
    (if bytes (shared w) x 0 (width s) = bytes (shared v) x 0 (width s) then .idle else .more)
    2 w = .inr c
  split
  · refine ⟨ne.choose,ne.choose_spec,?_⟩
    change output (step s x v) (finish s) 0 w = _
    rw [finish,dite_eq_left ne]
    rfl
  · change ∃ c ∈ s, output (step s x v)
      (decode s (bytes (shared w) x (width s) (Fintype.card ↥s))) 1 w = .inr c
    unfold decode
    split
    next h => exact ⟨h.choose.val,h.choose.property,rfl⟩
    · refine ⟨ne.choose,ne.choose_spec,?_⟩
      change output (step s x v) (finish s) 0 w = _
      rw [finish,dite_eq_left ne]
      rfl

theorem allowed (q : ℕ) (w : World) (state : State s) (c : Case)
    (out : output (step s x v) state q w = .inr c) : c ∈ s := by
  induction q generalizing state with
  | zero =>
    cases state <;> simp only [output,prefixAt,take,step,run,
      CanonicalTranscriptSampler.run_pure,reduceCtorEq,Sum.inr.injEq] at out
    subst c
    exact Subtype.property _
  | succ q ih =>
    cases state with
    | initial => exact ih (if bytes (shared w) x 0 (width s) = bytes (shared v) x 0 (width s)
        then .idle else .more) out
    | more => exact ih (decode s (bytes (shared w) x (width s) (Fintype.card ↥s))) out
    | idle => exact ih .delay out
    | delay => exact ih (finish s) out
    | result d =>
      have eq : d.val = c := Sum.inr.inj out
      exact eq ▸ d.property

theorem legal : within (step s x v) .initial ↑s := by
  intro q c m
  obtain ⟨w,h⟩ := (WhirReplayPool.reachable _ _ _ _).mp m
  exact allowed s x v q w _ c h

theorem only_key (q : ℕ) (w : World) (state : State s) :
    ∀ y ∈ keys (path (prefixAt (step s x v) state q) w), y = x := by
  have add (x : Input) (i : ℕ) (xs : Input) (l : Trace)
      (ok : ∀ y ∈ keys l, y = x) : ∀ y ∈ keys (.output x i xs :: l), y = x := by
    intro y hy
    obtain ⟨o,m,h⟩ := List.mem_filterMap.mp hy
    rcases List.mem_cons.mp m with rfl|m
    · simp [WhirMerkleCache.keyOf] at h
      exact h.2.symm
    · exact ok y (List.mem_filterMap.mpr ⟨o,m,h⟩)
  induction q generalizing state with
  | zero =>
    cases state <;> change ∀ y ∈ keys [], y = x <;> simp [keys]
  | succ q ih =>
    cases state with
    | initial =>
      exact add x 0 (bytes (shared w) x 0 (width s)) _
        (ih (if bytes (shared w) x 0 (width s) = bytes (shared v) x 0 (width s) then .idle else .more))
    | more =>
      exact add x (width s) (bytes (shared w) x (width s) (Fintype.card ↥s)) _
        (ih (decode s (bytes (shared w) x (width s) (Fintype.card ↥s))))
    | idle => exact ih .delay
    | delay => exact ih (finish s)
    | result => change ∀ y ∈ keys [], y = x; simp [keys]

theorem reads (w : World) : WhirSwitchWork.reads (step s x v) .initial w ≤ 1 := by
  refine iSup_le fun q => ?_
  have small : (keys (path (prefixAt (step s x v) .initial q) w)).toFinset.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    exact (only_key s x v q w .initial a (List.mem_toFinset.mp ha)).trans
      (only_key s x v q w .initial b (List.mem_toFinset.mp hb)).symm
  exact_mod_cast small

theorem logged :
    actual s x v ∈ logs (WhirLogSelection.record (prefixAt (step s x v) .initial 2)) := by
  have h : path (prefixAt (step s x v) .initial 2) v = actual s x v :=
    congrArg Prod.snd (actual_run s x v v rfl)
  rw [← h]
  exact WhirLifetimeSearch.member _ v

theorem actual_keys : keys (actual s x v) = [x] := by
  simp [keys,actual,WhirMerkleCache.keyOf,bytes_length,width]

theorem attained (c : ↥s) (h : conflict x v c.val) :
    c.val ∈ WhirSwitchWork.extra (step s x v) .initial 2 (actual s x v) x := by
  obtain ⟨r,m,j,hit,ne⟩ := h
  let w := back s x v c
  let p := prefixAt (step s x v) .initial 2
  have eq := actual_run s x v w (prefix_same s x v c)
  have done : output (step s x v) .initial 2 w = .inl .delay := congrArg Prod.fst eq
  have log : path p w = actual s x v := congrArg Prod.snd eq
  have mem : c.val ∈ WhirReplayPool.pool (step s x v) .initial 2 w :=
    (WhirReplayPool.member _ _ _ _ _).mpr ⟨r,m,forced s x v c m hit ne⟩
  have alt := WhirInputSwitch.locate (step s x v) .initial 2 w c.val mem (by rw [done]; simp)
  change ∃ y ∈ keys (path p w), c.val ∈ WhirInputSwitch.alternatives
    (step s x v) .initial 2 (path p w) y at alt
  rw [log,actual_keys] at alt
  obtain ⟨y,my,a⟩ := alt
  have hy := List.mem_singleton.mp my
  subst y
  refine Finset.mem_sdiff.mpr ⟨a,?_⟩
  have val : WhirLogSelection.chosen p (actual s x v) = .inl .delay := by
    rw [← log,WhirLifetimeSearch.value]
    exact done
  unfold WhirSwitchWork.picked
  rw [val]
  exact Finset.notMem_empty _

end
end FormalProof4FHE.HasteBoots.WhirDegreeWitness
