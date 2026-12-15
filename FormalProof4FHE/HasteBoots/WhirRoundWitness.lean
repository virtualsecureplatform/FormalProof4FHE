module
public import FormalProof4FHE.HasteBoots.WhirCausalSafety

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirRoundWitness
open InputIndexedOracle NativeTranscript
open WhirGoldFour (K)
open WhirOodBinding (Config Root row put)
open WhirCandidateLedger (Slot)
open WhirFoldTransfer (Attempt sample encoded expand layout)
open WhirCosetEvaluation (domain value)
open WhirProofLoop (Word challenges execute Record advance)
open WhirPublicRounds (Poly)
open WhirSharedSumcheck (State folds dot)
open WhirCausalBack (Alphas shape reverse)
open WhirCausalQueries (Enough)
open WhirForkExecution (Passed)
open scoped Classical
noncomputable section

variable {b k d t g : ℕ} (cfg : Config b k d t g) (a : Attempt b k)

def agrees (f : ℕ → K) :=
  ∀ j ∈ sample cfg.w d a.word a.alpha a.target, encoded cfg.w d k f j = a.word j

theorem near (hit : Enough cfg a) {f : ℕ → K} (matchesAll : agrees cfg a f) :
    (cfg.src a.word).near f := by
  unfold Enough at hit
  rw [← WhirFoldTransfer.size] at hit
  refine hit.trans (Finset.card_le_card ?_)
  intro x hx
  obtain ⟨⟨i,j⟩,hi,rfl⟩ := Finset.mem_image.mp hx
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  change value (d+k) f (domain cfg.w (b+k) (layout b k (i,j))) =
    a.word ((layout b k).symm (layout b k (i,j))).1 ((layout b k).symm (layout b k (i,j))).2
  rw [Equiv.symm_apply_apply,WhirFoldTransfer.address]
  exact congrFun (matchesAll i (Finset.mem_product.mp hi).1) j

theorem unique (hit : Enough cfg a) {f h : ℕ → K} (hf : agrees cfg a f) (hh : agrees cfg a h) :
    ∀ i < 2^(d+k), f i = h i := by
  have inj : Function.Injective (domain cfg.w (b+k)) := by
    simpa using WhirCosetEvaluation.injective (b := b+k) (k := 0) (w := cfg.w)
      WhirGoldFour.two (cfg.params.2.1.trans (by decide)) cfg.params.1 cfg.half
  apply WhirFoldTransfer.unique _ inj (expand k (sample cfg.w d a.word a.alpha a.target))
  · rw [WhirFoldTransfer.size]
    exact (WhirClassicalRounds.numeric cfg.cert).1.1.trans hit
  intro x hx
  obtain ⟨⟨i,j⟩,hi,rfl⟩ := Finset.mem_image.mp hx
  have mem := (Finset.mem_product.mp hi).1
  rw [WhirFoldTransfer.address]
  exact congrFun ((hf i mem).trans (hh i mem).symm) j

def source (i : Slot) := row (cfg.src a.word) i

/-- One list entry simultaneously explains every passing block, the
folded coefficients and the sumcheck state at the start of the round. -/
structure Certified (s : State K) (u : World) (i : Slot) : Prop where
  valid : WhirFoldTransfer.valid cfg.w d t g a u
  enough : Enough cfg a
  nearby : (cfg.src a.word).near (source cfg a i)
  correct : (put s (source cfg a i)).Correct
  folded : ∀ j < 2^d, a.target j = folds (List.ofFn a.alpha) (source cfg a i) j
  blocks : agrees cfg a (source cfg a i)
  only : ∀ h, agrees cfg a h → ∀ j < 2^(d+k), source cfg a i j = h j

variable {u : World} {log : List Observation} {s : State K}
    {pr : NativeRootMessage.Digest} {round fuel : ℕ} {pre : Input}
    {msg : Fin k → Poly} {out : Record k}

theorem certify (run : Passed u log (execute pr round fuel k msg 0 pre s.sigma) out)
    (eq : a.alpha = challenges out) (size : s.size = 2^(d+k))
    (safe : Alphas (cfg.src a.word) msg out s)
    (clean : WhirCausalFold.Recovers cfg a.word a.alpha)
    (valid : WhirFoldTransfer.valid cfg.w d t g a u) (hit : Enough cfg a)
    (correct : (put (advance k msg out s) a.target).Correct) :
    ∃ i, Certified cfg a s u i := by
  obtain ⟨f,folded,matchAll⟩ := clean _ hit
  have good := near cfg a hit matchAll
  let src := cfg.src a.word
  obtain ⟨i,hi⟩ := src.book.covers _ (WhirOodBinding.listed src f good)
  have same : ∀ j < 2^(d+k), source cfg a i j = f j := by
    unfold source row
    rw [show (cfg.src a.word).book.slot i = _ from hi]
    exact WhirOodBinding.represents_poly _ _
  have blocks : agrees cfg a (source cfg a i) := by
    intro j hj
    rw [← matchAll j hj]
    funext l
    exact WhirOodBinding.value_congr same _
  have nearSlot := near cfg a hit blocks
  have rel : ∀ j < 2^d, a.target j = folds (List.ofFn a.alpha) (source cfg a i) j := by
    intro j hj
    exact (folded j hj).trans (WhirOodBinding.folds_congr (List.ofFn a.alpha) _ _
      (by rw [List.length_ofFn]; exact fun l hl => (same l hl).symm) j hj)
  refine ⟨i,valid,hit,nearSlot,?_,rel,blocks,fun _ => unique cfg a hit blocks⟩
  refine reverse (d := d) (s := put s (source cfg a i)) run size (safe i nearSlot) ?_
  obtain ⟨len,_,update⟩ := shape msg out s (source cfg a i)
  rw [size,pow_add,Nat.mul_div_cancel _ (by positivity)] at len
  rw [update]
  let e := advance k msg out s
  change dot e.size _ e.weight = e.sigma
  change dot e.size a.target e.weight = e.sigma at correct
  rw [eq] at rel
  rw [← correct,dot,dot,show e.size = 2^d from len]
  exact Finset.sum_congr rfl (fun l hl => by rw [rel l (Finset.mem_range.mp hl)]; rfl)

open WhirProofLoop (Stage Output shift roundProgram)
open WhirOodBinding (Edge)
open WhirTrialBuilder (attempt)
open WhirCausalPull (Matches)

variable {S R : Type} {q : ℕ} {edge : Edge S R q b k d t g}
    {p : Stage k} {o : Output k} {opening : List ℕ → WhirForkExecution.Check Unit}
    {word : Word b k} {dst : Root d} {response : Fin (2^b) → K}

structure Joined (cfg : Config b k d t g) (p : Stage k) (o : Output k) (word : Word b k)
    (response : Fin (2^b) → K) (dst : Root d) (i : Slot) : Prop where
  target : ∀ j < 2^d, (attempt p o word dst).target j = row dst i j
  point : value d (row dst i) o.reply.z = WhirMultiProof.extValue p.msg.ood
  openings : ∀ l : Fin (2^b), l.val ∈ o.reply.queries.unique →
    response l = value d (row dst i) (domain (cfg.w^(2^k)) b l)

theorem transfer (run : Passed u log (roundProgram round fuel q edge s pre p opening) o)
    (size : s.size = 2^(d+k))
    (alpha : Alphas (edge.src word) p.checks o.trace s)
    (gamma : WhirCausalBack.Gammas edge.toConfig dst p o response s)
    (clean : WhirCausalFold.Recovers edge.toConfig word (challenges o.trace))
    (uniq : WhirCausalOod.Unique dst o.reply.z)
    (test : WhirCausalQueries.Tested edge.toConfig (attempt p o word dst) u)
    (auth : Matches edge.w o word response)
    {i : Slot} (nearby : dst.near (row dst i))
    (correct : (put ((shift q edge s p o response).next o.reply.gamma) (row dst i)).Correct) :
    Joined edge.toConfig p o word response dst i ∧
      ∃ j, Certified edge.toConfig (attempt p o word dst) s u j := by
  obtain ⟨base,points⟩ := WhirSharedSumcheck.shift_back _ _ (gamma i nearby) correct
  let e := advance k p.checks o.trace s
  have len := (shape p.checks o.trace s (row dst i)).1
  rw [size,pow_add,Nat.mul_div_cancel _ (by positivity)] at len
  obtain ⟨ok,eval⟩ := WhirCausalPull.valid run uniq auth (put e (row dst i)) len nearby points
  change value d (row dst i) o.reply.z = _ at eval
  let a := attempt p o word dst
  have eq : ∀ j < 2^d, a.target j = row dst i j := by
    simp only [a,attempt,WhirTrialBuilder.selected,uniq _ nearby _ eval]
    exact WhirOodBinding.represents_poly _ _
  refine ⟨⟨eq,eval,?_⟩,certify edge.toConfig a (WhirCausalMachine.messages run).1 rfl
    size alpha clean ok (test ok) ?_⟩
  · intro l hl
    have matched := auth l hl
    have tests := ok.2.2
    obtain ⟨_,_,rest⟩ := WhirForkExecution.split run
    obtain ⟨_,ex,rest⟩ := WhirForkExecution.split rest
    obtain ⟨_,_,ret⟩ := WhirForkExecution.split rest
    obtain rfl := WhirForkExecution.returned ret
    obtain ⟨_,_,rest⟩ := WhirForkExecution.split ex
    obtain ⟨queries,draw,rest⟩ := WhirForkExecution.split rest
    obtain ⟨_,_,ret⟩ := WhirForkExecution.split rest
    obtain rfl := WhirForkExecution.returned ret
    change l.val ∈ queries.ordered.mergeSort.dedup at hl
    rw [(WhirProofRounds.drawn draw).2.2.2.1] at hl
    obtain ⟨m,hm,he⟩ := tests l.val hl
    obtain rfl := Fin.ext hm
    exact matched.symm.trans (he.trans (WhirOodBinding.value_congr eq _))
  · change dot e.size a.target e.weight = e.sigma
    change dot e.size (row dst i) e.weight = e.sigma at base
    rw [← base,dot,dot,show e.size = 2^d from len]
    exact Finset.sum_congr rfl (fun l hl => by rw [eq l (Finset.mem_range.mp hl)])

end
end FormalProof4FHE.HasteBoots.WhirRoundWitness
