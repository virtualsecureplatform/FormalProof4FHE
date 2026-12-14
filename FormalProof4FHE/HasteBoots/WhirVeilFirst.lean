module
public import FormalProof4FHE.HasteBoots.WhirVeilWire
public import FormalProof4FHE.HasteBoots.WhirOpeningRows

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirVeilFirst
open WhirGoldFour (K)
open WhirCosetEvaluation (inverses)
open WhirCosetFold (fold)
open WhirSharedSumcheck (State gammaTag)
open WhirOodBinding (Ticket Node put row BlockTrace coverage pointTag)
open WhirOpeningRows (constraints linked drawn unique)
open WhirPriorScalars (Ready View)
open WhirMainFold (Edge Connects)
open WhirMainInner (Batch corrected)
open WhirFoldTransfer (layout vertices Draws)
open WhirSharedMachine (shared history)
open WhirMultiProof (Quartic extValue)
open WhirVeilWire (Sound blocks response cell index Proof points message)
open WhirMainStages (tailOf)
open WhirAuxLinear (poly)
open WhirProofRounds (Queries draw)
open InputIndexedOracle NativeTranscript
noncomputable section

variable {S R : Type} {q g b k d n : ℕ} (step : S → OracleMachine.Command S R) (start : S)
    (c : Edge S R q b k d n g) (w : World) (a : Ticket c.r b k)

def expected (j : Fin (2^b)) := fold (inverses c.w k j) k (a.word j) a.alpha

def nextNode (last : State K) (resp : Fin (2^b) → K) (gamma : K) : Node d :=
  ⟨c.dst a.pre a.view,(constraints c.w a w n d resp last).next gamma⟩

/-- The shift reader uses the earlier word. Its equality is independent of
the later VEIL message and of the order of the authentication openings. -/
structure Trace (initial last : State K) (gamma : K) (tr : Transcript) (out : Queries)
    (shift : Input) (view : View c.r) : Prop where
  drawOk : WhirForkExecution.Passed w (history step q start w).2 (draw tr a.nonce g b n) out
  seed : out.seed = a.seed
  ready : Ready c.profile a.pre c.plan w a.view
  point : ∃ post, WhirGamma.completed c.profile pointTag a.pre post a.z (shared w)
    (history step q start w).2
  covered : coverage step start q c.dst c.pick n a w
  draws : Draws c.profile c.plan c.read w (history step q start w).2 k
    (vertices (inverses c.w k) a.word) a.alpha
  sums : BlockTrace step start q c.profile c.plan c.states c.msg w (c.src a.word)
    a.alpha initial last
  before : Ready c.profile out.post.input c.plan w view
  done : WhirGamma.completed c.profile gammaTag out.post.input (out.post.input ++ shift)
    gamma (shared w) (history step q start w).2
  reader : ∀ i, let dst := c.dst a.pre a.view
    dst.near (row dst i) → c.shifts i out.post.input view =
      constraints c.w a w n d (expected c a) (put last (row dst i))

theorem connects {initial last : State K} {gamma : K} {tr : Transcript} {out : Queries}
    {shift : Input} {view : View c.r}
    (run : Trace step start c w a initial last gamma tr out shift view)
    (resp : Fin (2^b) → K) (same : ∀ j : Fin (2^b), j.val ∈ unique a w n → expected c a j = resp j)
    (size : n ≤ 106) :
    Connects step start q c w ⟨c.src a.word,initial⟩ (nextNode c w a last resp gamma) := by
  obtain ⟨_,len,pow,_,_⟩ := WhirProofRounds.drawn run.drawOk
  rw [run.seed] at len pow
  refine ⟨a,last,rfl,rfl,run.sums,?_⟩
  intro i near
  let dst := c.dst a.pre a.view
  let base := put last (row dst i)
  refine ⟨constraints c.w a w n d resp base,gamma,?_,?_,rfl,rfl⟩
  · exact ⟨run.ready,run.point,run.covered,run.draws,
      linked c.w a w n resp base run.sums.1 ⟨len,pow⟩ same⟩
  · refine ⟨out.post.input,_,view,run.before,?_,run.done,Nat.succ_le_succ size⟩
    refine (run.reader i near).trans ?_
    have eq : (fun j => expected c a (drawn a w n j)) = fun j => resp (drawn a w n j) :=
      funext fun j => same _ ((WhirOpeningRows.sampled a w n _).mpr ⟨j,rfl⟩)
    unfold constraints
    rw [eq]

open WhirMainInner (Readers schedule node initial)
open NativeRootMessage (Digest)

variable (pr : Digest) (grind : g = 17 ∨ g = 18) (cfg : Readers S R q) (v : Batch)

theorem first {tailEnd queryEnd : ℕ} (sound : Sound tailEnd queryEnd pr step start q w)
    (ticket : Ticket cfg.first.r 19 1)
    (word : ticket.word = fun i j => corrected v (layout 19 1 (i,j)))
    {last : State K} {gamma : K} {tr : Transcript} {out : Queries}
    {shift : Input} {view : View cfg.first.r}
    (run : Trace step start (schedule pr grind cfg).first w ticket (initial v) last gamma tr out shift view)
    (past post : Input) (raw : Fin (blocks out.post.input).length → Fin 2 → K)
    (y : Proof out.post.input) (quot : Fin 227 → Quartic) (z : K)
    (auth : ∀ i j, raw i j = v.row.1 (cell out.post.input (index out.post.input i j)))
    (prior : past <+: tr.input) (tail : v.tail = tailOf past)
    (tl : past.length = tailEnd) (ql : out.post.input.length = queryEnd)
    (done : WhirGamma.completed pr WhirVeilBatch.tag
      (out.post.input ++ shift ++ message out.post.input y quot) post z
      (shared w) (history step q start w).2)
    (ok : WhirVeilBatch.Verify (poly v.tail) (poly (fun i => extValue (quot i)))
      (points out.post.input) (fun i => extValue (y i)) z) :
    Connects step start q (schedule pr grind cfg).first w (node pr grind cfg v)
      (nextNode (schedule pr grind cfg).first w ticket last
        (response out.post.input raw y (WhirMainInner.generator 20) ticket.alpha) gamma) := by
  have early := prior.trans (WhirShiftBytes.queries 19 106 run.drawOk).1
  rw [tail] at ok
  have good := sound past _ shift post y quot z early tl ql done ok
  rw [← tail] at good
  have root : node pr grind cfg v =
      ⟨(schedule pr grind cfg).first.src ticket.word,initial v⟩ := by rw [word]; rfl
  rw [root]
  refine connects step start (schedule pr grind cfg).first w ticket run
    (response out.post.input raw y (WhirMainInner.generator 20) ticket.alpha) ?_ (by decide)
  intro j mem
  have sampled := WhirVeilWire.sampled run.drawOk
  rw [run.seed] at sampled
  unfold expected
  rw [word]
  exact WhirVeilWire.agrees _ raw y _ ticket.alpha v auth good j (by rw [sampled]; exact mem)

end
end FormalProof4FHE.HasteBoots.WhirVeilFirst
