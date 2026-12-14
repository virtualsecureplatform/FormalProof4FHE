module
public import FormalProof4FHE.HasteBoots.WhirFirstTouch

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirAttemptReceipt
open InputIndexedOracle NativeTranscript
open WhirJointQueries (Seed Nonce Log queryInput powInput seedPhase)
open WhirFoldTransfer (Attempt unused fresh covered)
open WhirSharedMachine (history)
open WhirFirstTouch (Seen input pick)
open WhirAttemptKey (Valid)
open NativeRootMessage (Digest)
open scoped Classical
noncomputable section

def receipt (x y : Input) :=
  x ++ TranscriptFrame.encode ⟨3,utf8 "WHIR PoW seed v1",y⟩

def Logged (log : List Observation) (y data : Input) :=
  ∃ x, Observation.output x 0 y ∈ log ∧ data = receipt x y

/-- The verifier asks for the PoW hash immediately after the seed response. -/
def Last (log : List Observation) (y data : Input) :=
  ∃ x, log.getLast? = some (.output x 0 y) ∧ data = receipt x y

/-- Any earlier observations that determine the first k bytes can identify
the seed input. The full output bytes are present in the PoW request. -/
def Match (log : List Observation) (y : Input) (k : ℕ) (x : Input) :=
  log.any (WhirSharedMachine.exposed x) = true ∧
    ∀ v, ObservationReplay.Agrees v (log.map WhirSharedMachine.view) →
      bytes v x 0 k = y.take k

def Identified (log : List Observation) (y data : Input) :=
  ∃ k ≤ y.length, ∃ x, Match log y k x ∧
    (∀ z, Match log y k z → z = x) ∧ data = receipt x y

theorem take_bytes (v : World) (x : Input) {a b : ℕ} (le : a ≤ b) :
    (bytes v x 0 b).take a = bytes v x 0 a := by
  apply List.ext_getElem
  · simp [bytes,min_eq_left le]
  · intro i hi hj
    simp [bytes,List.getElem_take,block]

theorem shorter {l : List Observation} {y x : Input} {a b : ℕ} (le : a ≤ b)
    (h : Match l y b x) : Match l y a x := by
  refine ⟨h.1,?_⟩
  intro v hv
  have eq := congrArg (List.take a) (h.2 v hv)
  rw [List.take_take,min_eq_left le] at eq
  exact (take_bytes v x le).symm.trans eq

theorem unambiguous {l : List Observation} {y x z : Input}
    (h : Identified l y x) (g : Identified l y z) : x = z := by
  obtain ⟨a,_,u,m,f,rfl⟩ := h
  obtain ⟨b,_,v,n,j,rfl⟩ := g
  rcases le_total a b with le|le
  · rw [f v (shorter le n)]
  · rw [j u (shorter le m)]

theorem direct {l : List Observation} {y x z : Input} (len : y.length = 32)
    (h : Logged l y x) (g : Identified l y z) : x = z := by
  obtain ⟨u,mem,rfl⟩ := h
  obtain ⟨a,le,v,_,unique,rfl⟩ := g
  have m : Match l y y.length u := by
    refine ⟨List.any_eq_true.mpr ⟨_,mem,by simp [WhirSharedMachine.exposed,len]⟩,?_⟩
    intro w hw
    rw [List.take_length]
    exact hw _ (List.mem_map_of_mem mem)
  rw [unique u (shorter le m)]

def Known (log : List Observation) (s : Seed) :=
  Last log s.1 s.2.input ∨
    (Logged log s.1 s.2.input ∧ ∀ data, Logged log s.1 data → data = s.2.input) ∨
    Identified log s.1 s.2.input

theorem adjacent {tr : Transcript} {u : World} {log : List Observation}
    (h : log.getLast? = some (.output (requestInput tr (utf8 "WHIR PoW seed v1") 32) 0
      (seedPhase tr u).run.1.1)) :
    Known log (seedPhase tr u).run.1 :=
  Or.inl ⟨_,h,rfl⟩

theorem recorded {tr : Transcript} {u : World} {log : List Observation}
    (h : Observation.output (requestInput tr (utf8 "WHIR PoW seed v1") 32) 0
      (seedPhase tr u).run.1.1 ∈ log)
    (unique : ∀ x, Observation.output x 0 (seedPhase tr u).run.1.1 ∈ log →
      x = requestInput tr (utf8 "WHIR PoW seed v1") 32) :
    Known log (seedPhase tr u).run.1 := by
  refine Or.inr (Or.inl ⟨⟨_,h,rfl⟩,?_⟩)
  rintro _ ⟨x,hx,rfl⟩
  rw [unique x hx]
  rfl

def restore (t : ℕ) (log : List Observation) (xs y : Input) (n : Nonce) :=
  if xs.length = 51 then
    if h : ∃ data, Last log y data then h.choose else
    if h : ∃ data, Logged log y data then h.choose else
    if h : ∃ data, Identified log y data then h.choose else []
  else
    if h : ∃ s : Seed, Valid s ∧ xs = queryInput s n t then h.choose.2.input else []

variable {S A : Type} (step : S → OracleMachine.Command S A) (start : S)
    (q : ℕ) {u : World} {s : Seed} {n : Nonce} {b k t : ℕ}

def Current (t : ℕ) (s : Seed) (n : Nonce) (u : World) (i : Fin (q+1)) :=
  fresh t (⟨s,n,0,0,0⟩ : Attempt 0 0) (history step i start u).2 ∧
  ¬ fresh t (⟨s,n,0,0,0⟩ : Attempt 0 0) (history step (i.val+1) start u).2

def Available (t : ℕ) (s : Seed) (n : Nonce) (u : World) :=
  ∀ i, Current step start q t s n u i →
    let h := WhirCompletion.full step start i.val t u
    input step h.1 = powInput s n → Known h.2 s

def read (pr : Digest) (t : ℕ) (h : Log (S ⊕ A)) : Seed × Nonce :=
  let p := pick step t h
  ((p.1,⟨restore t h.2 (input step h.1) p.1 p.2,pr⟩),p.2)

theorem restored {log : List Observation} {xs : Input} (a : Valid s)
    (key : xs = powInput s n ∨ xs = queryInput s n t)
    (avail : xs = powInput s n → Known log s) :
    restore t log xs s.1 n = s.2.input := by
  rcases key with h|h
  · rw [restore,ite_eq_left (h ▸ WhirSharedShake.short s a.1 n : xs.length = 51)]
    split
    next last =>
      obtain ⟨x,hx,eq⟩ := last.choose_spec
      rcases avail h with ⟨z,hz,e⟩|⟨_,unique⟩|frag
      · have same : x = z := (Observation.output.inj (Option.some.inj (hx.symm.trans hz))).1
        rw [eq,same,e]
      · exact unique _ ⟨x,List.mem_of_getLast? hx,eq⟩
      · exact direct a.1 ⟨x,List.mem_of_getLast? hx,eq⟩ frag
    next no =>
      rcases (avail h).resolve_left (fun v => no ⟨_,v⟩) with ⟨found,unique⟩|frag
      · have ex : ∃ data, Logged log s.1 data := ⟨_,found⟩
        rw [dite_eq_left ex]
        exact unique _ ex.choose_spec
      · split
        next raw => exact direct a.1 raw.choose_spec frag
        next =>
          have ex : ∃ data, Identified log s.1 data := ⟨_,frag⟩
          rw [dite_eq_left ex]
          exact unambiguous ex.choose_spec frag
  · have ex : ∃ r : Seed, Valid r ∧ xs = queryInput r n t := ⟨_,a,h⟩
    have long : xs.length ≠ 51 := by rw [h]; exact (WhirSharedShake.long s n t).ne'
    rw [restore,ite_eq_right long,dite_eq_left ex]
    exact (WhirAttemptKey.query ex.choose_spec.1 a (ex.choose_spec.2.symm.trans h)).2.1

theorem read_eq {a : Attempt b k} {pr : Digest} {i : Fin (q+1)}
    (valid : Valid a.seed) (profile : a.seed.2.profile = pr)
    (done : Seen (history step q start u).2 a.seed a.nonce)
    (avail : Available step start q t a.seed a.nonce u)
    (before : unused step start t a u i.val)
    (last : i.val = q ∨ ¬ unused step start t a u (i.val+1)) :
    Current step start q t a.seed a.nonce u i ∧
    read step pr t (WhirCompletion.full step start i t u) = (a.seed,a.nonce) := by
  have after := last.resolve_left (fun eq =>
    WhirFirstTouch.spent step start (a := a) valid done t (eq ▸ before))
  have cur : Current step start q t a.seed a.nonce u i := ⟨before,after⟩
  have key := WhirFirstTouch.key step start valid before after
  have data := restored valid key (avail i cur)
  have eq := WhirFirstTouch.picked step start valid done before last
  change pick step t (WhirCompletion.full step start i t u) = _ at eq
  refine ⟨cur,?_⟩
  simp only [read,eq,← profile]
  unfold WhirCompletion.full at data ⊢
  rw [data]

end
end FormalProof4FHE.HasteBoots.WhirAttemptReceipt
