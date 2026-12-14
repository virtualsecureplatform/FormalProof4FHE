module
public import FormalProof4FHE.HasteBoots.WhirCausalTrace

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirCausalFold
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open WhirGoldFour (K)
open WhirProofLoop (execute post Record challenges Word)
open WhirPublicRounds (Poly frame)
open WhirForkExecution (Passed split returned sampled)
open WhirSharedMachine (history shared)
open WhirSharedSumcheck (alphaTag etaTag)
open WhirPriorScalars (View Request rate Ready back stop)
open WhirKeyCache (Decoded Selectors decode Stable)
open WhirMultiProof (Cache)
open WhirMerkleCache (cache)
open WhirAgreement (Cube reduce Line tensorBad layerBad base delta)
open WhirFoldTransfer (Frame Draws vertices close sample)
open WhirCosetEvaluation (domain inverses)
open WhirAlphaPlan (plan width size reads earlier)
open WhirRowReplay (stride)
open WhirNonceLocator (Locator Correct)
open WhirOodBinding (Config)
open scoped Classical
noncomputable section

variable {S R : Type} {n r b k d t g E : ℕ} (pr ctx : Digest) (sel : Selectors)
    (step : S → OracleMachine.Command S R) (start : S) (q : ℕ)
    (requests : Fin r → Request)

def localRead (read : Input → Decoded → View r → Frame n) (c : Cache) (xs : Input) :=
  read xs (decode pr ctx sel (WhirRowSearch.streamKey pr alphaTag xs) c)

theorem sequential {I : Type} {C : I → Submodule K (Fin n → K)}
    (read : Input → Decoded → View r → Frame n) (line : Line C E) :
    ∃ exc : Set World, law exc ≤ rate q E ∧
      ∀ u ∉ exc, Stable step start q pr ctx sel u → ∀ h f α,
        Draws pr requests (localRead pr ctx sel read (cache step start q u)) u
          (history step q start u).2 h f α → α ∉ tensorBad C h f := by
  obtain ⟨exc,sz,good⟩ := WhirKeyCache.charge step start q pr ctx sel alphaTag requests
    (fun xs v a => layerBad C (base (read xs v a).2) (delta (read xs v a).2)) E
    (fun _ _ _ => WhirAgreement.layer_bound line _ _)
  refine ⟨exc,sz,?_⟩
  intro u outside stable h
  induction h with
  | zero =>
    intro f α _ hit
    obtain ⟨i,hi,j,miss⟩ := (Finset.mem_filter.mp hit).2
    have eq : j = Fin.elim0 := by funext l; exact Fin.elim0 l
    rw [eq] at miss
    exact miss hi
  | succ h ih =>
    intro f α draws hit
    rw [Draws] at draws
    obtain ⟨pre,post,v,ready,same,done,rest⟩ := draws
    have clean := good u outside stable pre post _ done v ready
    unfold localRead at same
    rw [same] at clean
    exact ih _ _ rest (WhirAgreement.descend C f α hit clean)

variable (cfg : Config b k d t g)

def Recovers (word : Word b k) (α : Fin k → K) :=
  ∀ target, cfg.cert.A ≤ (sample cfg.w d word α target).card * 2^k →
    close cfg.w d cfg.cert.A word α target

theorem adaptive (read : Input → Decoded → View r → Frame (2^b)) :
    ∃ exc : Set World, law exc ≤ (q : ENNReal) * (1 / 2^189) ∧
    ∀ u ∉ exc, Stable step start q pr ctx sel u → ∀ (v : Word b k) (α : Fin k → K),
      Draws pr requests (localRead pr ctx sel read (cache step start q u)) u
        (history step q start u).2 k (vertices (inverses cfg.w k) v) α →
        Recovers cfg v α := by
  have width : b+k ≤ 64 := cfg.params.2.1.trans (by decide)
  have pos := cfg.params.1
  have two := WhirGoldFour.two
  have full : Function.Injective (domain cfg.w (b+k)) := by
    simpa using WhirCosetEvaluation.injective (b := b+k) (k := 0)
      (w := cfg.w) two width pos cfg.half
  have line := WhirOrdinary.gold_line cfg.cert _ full cfg.check.1 cfg.check.2.1
    cfg.check.2.2.1 cfg.check.2.2.2
  have lo := (WhirClassicalRounds.numeric cfg.cert).1.1
  have ap : 0 < cfg.cert.A := lt_of_lt_of_le (by positivity) lo
  have bound := WhirFoldTransfer.compressed width cfg.half full
    (WhirCosetEvaluation.injective two width pos cfg.half)
    (WhirFoldTransfer.needed lo) ((WhirFoldTransfer.blocks_iff ap).mp le_rfl) line
  obtain ⟨exc,sz,good⟩ := sequential pr ctx sel step start q requests read bound
  refine ⟨exc,sz.trans (WhirFoldTransfer.rate_bound q cfg.params.2.1),?_⟩
  intro u outside stable v α draws target hit
  exact WhirFoldTransfer.recover_close (WhirFoldTransfer.extract two width pos cfg.half
    (WhirFoldTransfer.needed lo) v α (good u outside stable k _ _ draws) target
    ((WhirFoldTransfer.blocks_iff ap).mpr hit)) hit

variable (round : ℕ)

/-- Reduce exactly the layers for which the scalar response already fits. -/
def scan (len : ℕ) :
    (h : ℕ) → ℕ → ℕ → (Fin h → K) → (Cube h → Fin n → K) → Frame n
  | 0,_,_,_,_ => ⟨0,fun _ _ => 0⟩
  | h+1,j,l,v,f =>
    let next := l + width round j + stride pr alphaTag
    if next ≤ len then scan len h (j+1) next (Fin.tail v) (reduce f (v 0)) else ⟨h,f⟩

variable {u : World} {log : List Observation} {fuel h j : ℕ}

theorem replay (read : Input → View r → Frame n)
    {msg : Fin h → Poly} {out : Record h} {pre : Input} {sigma : K}
    (f : Cube h → Fin n → K)
    (ok : Passed u log (execute pr round fuel h msg j pre sigma) out)
    (access : ∀ key : Input, pre <+: key → key <+: post h out pre →
      ∃ v, Ready pr key requests u v ∧
        read key v = scan pr round key.length h j pre.length
          (back pr (plan pr round h j pre.length) key.length (challenges out)) f) :
    Draws pr requests read u log h f (challenges out) := by
  induction h generalizing j pre sigma with
  | zero => trivial
  | succ h ih =>
    rw [execute] at ok
    obtain ⟨x,hx,rest⟩ := split (WhirProofProgram.ensured u ok).2
    obtain ⟨xs,tail,ret⟩ := split rest
    obtain rfl := returned ret
    let key := pre ++ frame round j (msg 0)
    have len : key.length = pre.length + width round j := by
      unfold key
      rw [List.length_append,size]
    have got := sampled pr fuel hx
    obtain ⟨sz,sub⟩ := WhirGateLoop.receipt got
    change x.1.length = key.length + stride pr alphaTag at sz
    have top := (reads pr round fuel tail).1
    simp only [post,Fin.cons_zero,Fin.tail_cons] at access
    obtain ⟨v,hv,eq⟩ := access key (List.prefix_append _ _) (sub.trans top)
    rw [Draws]
    refine ⟨key,x.1,v,hv,eq.trans ?_,got,?_⟩
    · have pos := WhirGateLoop.stride_pos pr alphaTag
      rw [scan,ite_eq_right (by rw [← len]; omega)]
    · change Draws pr requests read u log h (reduce f x.2) (challenges xs)
      apply ih _ tail
      intro whole lower upper
      have inc : key <+: whole := sub.trans lower
      obtain ⟨v',hv',eq'⟩ := access whole ((List.prefix_append _ _).trans inc) upper
      refine ⟨v',hv',eq'.trans ?_⟩
      have le : pre.length + width round j + stride pr alphaTag ≤ whole.length :=
        by rw [← len,← sz]; exact lower.length_le
      rw [scan,ite_eq_left le]
      have head : back pr (plan pr round (h+1) j pre.length)
          whole.length (challenges (Fin.cons x xs)) 0 = x.2 := by
        simp only [back,plan,Fin.cons_zero,stop,le,ite_true,challenges]
      rw [head,sz,len]
      rfl

open WhirTotalView (view ready)
open WhirRowSearch (streamKey)

variable {N : ℕ} (loc : Locator N) (offset : ℕ) (get : Decoded → K → Word b k)

def schedule (k : ℕ) : Fin (N*k+1) → Request :=
  Fin.cons ⟨etaTag,offset⟩ fun m =>
    let ix : Fin N × Fin k := finProdFinEquiv.symm m
    plan pr round k 0 (loc.offset ix.1) ix.2

def reader (w : K) (xs : Input) (v : Decoded) (a : View (N*k+1)) : Frame (2^b) :=
  let i := loc.locate xs
  scan pr round xs.length k 0 (loc.offset i) (fun j => a (finProdFinEquiv (i,j)).succ)
    (vertices (inverses w k) (get v (a 0)))

def Fits (c : Cache) (w : World) (pre : Input) (word : Word b k) :=
  ∀ x : Input, pre <+: x →
    get (decode pr ctx sel (streamKey pr alphaTag x) c)
      (view pr x (schedule pr round loc offset k) w 0) = word

theorem stage {msg : Fin k → Poly} {out : Record k} {pre : Input} {sigma : K}
    {word : Word b k} {c : Cache} (w : K) (good : u ∉ WhirTotalView.bad)
    (ok : Passed u log (execute pr round fuel k msg 0 pre sigma) out)
    (located : Correct loc pre) (matchesWord : Fits pr ctx sel round loc offset get c u pre word) :
    Draws pr (schedule pr round loc offset k)
      (localRead pr ctx sel (reader pr round loc get w) c) u log k
      (vertices (inverses w k) word) (challenges out) := by
  obtain ⟨i,len,found⟩ := located
  apply replay pr _ round _ _ ok
  intro key lower upper
  let planAll := schedule pr round loc offset k
  let a := view pr key planAll u
  have hv : Ready pr key planAll u a := ready _ _ _ _ good
  refine ⟨a,hv,?_⟩
  have proj : Ready pr key (plan pr round k 0 pre.length) u
      (fun j => a (finProdFinEquiv (i,j)).succ) := by
    intro j
    have h := hv (finProdFinEquiv (i,j)).succ
    simpa only [planAll,schedule,Fin.cons_succ,Equiv.symm_apply_apply,len] using h
  have alpha := WhirBlockAccess.unique proj (earlier pr round fuel ok upper)
  have wordEq : get (decode pr ctx sel (streamKey pr alphaTag key) c) (a 0) = word :=
    matchesWord key lower
  simp only [localRead,reader,found key lower,len,wordEq,alpha]

theorem block :
    ∃ exc : Set World, law exc ≤ (q : ENNReal) * (1 / 2^189) ∧
      ∀ u ∉ exc, Stable step start q pr ctx sel u → u ∉ WhirTotalView.bad →
      ∀ fuel msg pre sigma out word,
        Passed u (history step q start u).2 (execute pr round fuel k msg 0 pre sigma) out →
        Correct loc pre →
        Fits pr ctx sel round loc offset get (cache step start q u) u pre word →
        Recovers cfg word (challenges out) := by
  obtain ⟨e,sz,ok⟩ := adaptive pr ctx sel step start q (schedule pr round loc offset k)
    cfg (reader pr round loc get cfg.w)
  refine ⟨e,sz,?_⟩
  intro u out stable good fuel msg pre sigma recs word run found fit
  exact ok u out stable word _ (stage pr ctx sel round loc offset get cfg.w good run found fit)

end
end FormalProof4FHE.HasteBoots.WhirCausalFold
