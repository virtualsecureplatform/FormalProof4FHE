module
public import FormalProof4FHE.HasteBoots.WhirVeilOffsets

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirMainOpenings
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirGoldFour (K)
open WhirSharedMachine (history)
open WhirForkExecution (Check Passed next split)
open WhirProofProgram (ensure ensured)
open WhirJointQueries (Nonce seedPhase positions Log)
open WhirMultiProof (Quartic extValue extWord Cache Safe array ext_final ext_binding)
open WhirCosetEvaluation (inverses domain powEval)
open WhirCosetFold (fold)
open WhirProofRounds (Opening Queries draw drawn values authenticate auth)
open WhirSharedSumcheck (State)
open WhirOodBinding (Node Ticket Config BlockTrace Ends put)
open WhirFoldTransfer (Attempt covered Draws vertices)
open WhirGateWire (scalar)
open WhirMerkleCache (cache)
open WhirVeilFirst (Trace nextNode connects expected)
open WhirPriorScalars (View)
noncomputable section

variable {S R : Type} {g q b k d n : ℕ} (step : S → OracleMachine.Command S R)
    (start : S) (u : World)

def answer (gen : K) (alpha : Fin k → K) (op : Opening k) (out : Queries) (i : Fin (2^b)) :=
  fold (inverses gen k i) k (fun j => extValue (values op out.unique i.val j)) alpha

theorem middle (c : WhirMainFold.Edge S R q b k d n g) (ticket : Ticket c.r b k)
    {s e : State K} {gamma : K} {tr : Transcript} {out : Queries} {shift : Input} {view : View c.r}
    (run : Trace step start c u ticket s e gamma tr out shift view)
    (op : Opening k) {ctx root : Digest} {old : Cache} {round : ℕ}
    (word : ticket.word = extWord ctx round old root b k)
    (safe : Safe old (cache step start q u) root b)
    (ok : Passed u (history step q start u).2 (authenticate ctx root round b out.unique op) ())
    (size : n ≤ 106) :
    WhirMainFold.Connects step start q c u ⟨c.src ticket.word,s⟩
      (nextNode c u ticket e (answer c.w ticket.alpha op out) gamma) := by
  refine connects step start c u ticket run _ ?_ size
  intro i hi
  have order := (drawn run.drawOk).2.2.2.1
  rw [run.seed] at order
  have mem : i.val ∈ out.unique := by rw [Queries.unique,order]; exact hi
  unfold expected
  rw [word,ext_binding safe (auth step start q u ok) i mem]
  rfl

structure Final where
  poly : Fin 64 → Quartic
  nonce : Nonce
  opening : Opening 3

def target (p : Final) (j : ℕ) :=
  if h : j < 64 then extValue (p.poly ⟨j,h⟩) else 0

def commit (p : Final) (tr : Transcript) :=
  appendBytes tr (utf8 "WHIR final poly v1") (NativeUsizeMessage.encode 64 ++ array scalar p.poly)

abbrev compareAt (p : Final) (omega : K) (alpha : Fin 3 → K)
    (js : List ℕ) (i : Fin (2^12)) :=
  fold (inverses omega 3 i) 3 (fun j => extValue (values p.opening js i.val j)) alpha =
    powEval 6 (target p) (domain (omega^(2^3)) 12 i)

open scoped Classical in
def compareAll (p : Final) (omega : K) (alpha : Fin 3 → K)
    (js : List ℕ) (j : ℕ) : Check Unit :=
  if h : j < 2^12 then ensure (compareAt p omega alpha js ⟨j,h⟩) (.pure (some ()))
  else .pure none

theorem compared {w : World} {log : List Observation} {p : Final} {omega : K} {alpha : Fin 3 → K} {js : List ℕ}
    (ok : Passed w log (WhirProofProgram.each (compareAll p omega alpha js) js) ()) :
    ∀ j ∈ js, ∃ i : Fin (2^12), i.val = j ∧
      fold (inverses omega 3 i) 3 (fun l => extValue (values p.opening js j l)) alpha =
        powEval 6 (target p) (domain (omega^(2^3)) 12 i) := by
  intro j hj
  have hit := WhirProofProgram.each_ok w ok j hj
  unfold compareAll at hit
  split at hit
  next h => exact ⟨⟨j,h⟩,rfl,(ensured w hit).1⟩
  · exact (WhirProofProgram.rejected w hit).elim

def accumulate (p : Final) (weight : ℕ → K) (n : ℕ) :=
  (List.range n).foldl (fun acc i => acc + target p i * weight i) 0

theorem accumulated (p : Final) (weight : ℕ → K) (n : ℕ) :
    accumulate p weight n = ∑ i ∈ Finset.range n, target p i * weight i := by
  induction n with
  | zero => simp [accumulate]
  | succ n ih =>
    rw [Finset.sum_range_succ,← ih]
    simp only [accumulate,List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]

open scoped Classical in
def finish (tr : Transcript) (p : Final) (ctx root : Digest) (g : ℕ)
    (omega : K) (alpha : Fin 3 → K) (weight : ℕ → K) (sigma : K) : Check Unit :=
  next (draw (commit p tr) p.nonce g 12 39) fun a =>
  next (authenticate ctx root 3 12 a.unique p.opening) fun _ =>
  next (WhirProofProgram.each (compareAll p omega alpha a.unique) a.unique) fun _ =>
    ensure (accumulate p weight 64 = sigma) (.pure (some ()))

def attempt (tr : Transcript) (p : Final) (ctx root : Digest) (old : Cache)
    (alpha : Fin 3 → K) : Attempt 12 3 :=
  ⟨(seedPhase (commit p tr) u).run.1,p.nonce,extWord ctx 3 old root 12 3,alpha,target p⟩

theorem last (c : Config 12 3 6 39 g)
    (pick : Fin (q+1) → Log (S ⊕ R) → Attempt 12 3)
    (src : Node 9) (e : State K) (tr : Transcript) (p : Final)
    (ctx root : Digest) (old : Cache) (alpha : Fin 3 → K)
    (safe : Safe old (cache step start q u) root 12)
    (eq : src.root = c.src (extWord ctx 3 old root 12 3))
    (loop : BlockTrace step start q c.profile c.plan c.states c.msg u
      (c.src (extWord ctx 3 old root 12 3)) alpha src.state e)
    (samples : Draws c.profile c.plan c.read u (history step q start u).2 3
      (vertices (inverses c.w 3) (extWord ctx 3 old root 12 3)) alpha)
    (cover : covered step start q pick 39 (attempt u tr p ctx root old alpha) u)
    (ok : Passed u (history step q start u).2 (finish tr p ctx root g c.w alpha e.weight e.sigma) ()) :
    Ends step start q pick c u src := by
  obtain ⟨a,drawOk,rest⟩ := split ok
  obtain ⟨_,authOk,rest⟩ := split rest
  obtain ⟨_,points,dot⟩ := split rest
  obtain ⟨seed,len,pow,order,_⟩ := drawn drawOk
  let ticket := attempt u tr p ctx root old alpha
  have js : (positions ticket.seed ticket.nonce 12 39 u).mergeSort.dedup = a.unique := by
    change (positions (seedPhase (commit p tr) u).run.1 p.nonce 12 39 u).mergeSort.dedup = _
    rw [← seed,← order]
    rfl
  have seedEq : ticket.seed = a.seed := seed.symm
  refine ⟨ticket,e,eq,loop,cover,samples,?_,?_⟩
  · refine ext_final (ctx := ctx) (root := root) (old := old) (round := 3)
      (final := cache step start q u) (blocks := values p.opening a.unique)
      (aux := p.opening.path) ?_ ?_ rfl ⟨safe,?_⟩ ?_
    · rw [seedEq]; exact len
    · rw [seedEq]; exact pow
    · rw [js]; exact auth step start q u authOk
    · rw [js]; exact compared points
  · have checked := (ensured u dot).1
    rw [accumulated] at checked
    change WhirSharedSumcheck.dot e.size (target p) e.weight = e.sigma
    rw [loop.1]
    exact checked

open WhirAuthenticatedChain (Slot All snapshot ext_accept)
open WhirOpeningRows (Execution unique destination extValueAt ext_connects)

variable (slots : Fin 6 → Slot S R)

/-- The two middle openings and final opening on each branch can
share one cache safety event. -/
theorem safe {ctx root : Digest} {old : Cache} {round : ℕ} {js : List ℕ}
    {op : Opening k} {i : Fin 6}
    (good : All step start q slots u)
    (mark : snapshot step start q (slots i) u = ⟨ctx,root,old,b⟩)
    (ok : Passed u (history step q start u).2 (authenticate ctx root round b js op) ()) :
    Safe old (cache step start q u) root b := by
  have h := good i
  rw [mark] at h
  exact (ext_accept h (auth step start q u ok)).1

theorem third (c : WhirOodBinding.Edge S R q 13 4 9 59 g)
    (a : Ticket c.r 13 4) (s e : State K) (gamma : K)
    (op : Opening 4) {ctx root : Digest} {old : Cache} {i : Fin 6}
    (good : All step start q slots u)
    (mark : snapshot step start q (slots i) u = ⟨ctx,root,old,13⟩)
    (word : a.word = extWord ctx 2 old root 13 4)
    (ok : Passed u (history step q start u).2 (authenticate ctx root 2 13 (unique a u 59) op) ())
    (run : Execution u 59 step start c a s e
      (extValueAt 59 c a (values op (unique a u 59))) gamma) :
    WhirOodBinding.Connects step start q c u ⟨c.src a.word,s⟩
      (destination u 59 c a e (extValueAt 59 c a (values op (unique a u 59))) gamma) := by
  exact ext_connects u 59 step start c a s e _ gamma word
    ⟨safe step start u slots good mark ok,auth step start q u ok⟩ run

theorem final_safe {ctx root : Digest} {old : Cache} {i : Fin 6}
    {tr : Transcript} {p : Final} {omega sigma : K} {alpha : Fin 3 → K} {weight : ℕ → K}
    (good : All step start q slots u)
    (mark : snapshot step start q (slots i) u = ⟨ctx,root,old,12⟩)
    (ok : Passed u (history step q start u).2 (finish tr p ctx root g omega alpha weight sigma) ()) :
    Safe old (cache step start q u) root 12 := by
  obtain ⟨_,_,rest⟩ := split ok
  obtain ⟨_,h,_⟩ := split rest
  exact safe step start u slots good mark h

end
end FormalProof4FHE.HasteBoots.WhirMainOpenings
