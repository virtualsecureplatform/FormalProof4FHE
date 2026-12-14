module
public import FormalProof4FHE.HasteBoots.WhirAutomatic

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirDecodedReader
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirGoldFour (K)
open WhirMultiProof (Cache targets extWord Safe Collision extValue)
open WhirSharedPath (Instance sourceWord initialState)
open WhirDigestReads (On needed)
open WhirAuxFork (Parent)
open WhirFirstReader (Reader required block atEta state_eq seed select)
open WhirForkVerifier (Wire Output Accepted inst stage)
open WhirForkPath (Public)
open WhirMerkleCache (cache)
open WhirAuxMask (readRoot readClaim)
open WhirInitialReplay (prior requests)
open WhirTotalView (view bad)
open WhirRootReader (Read dest digest_eq)
open WhirProofRounds (key Message)
open WhirPriorScalars (View)
open WhirOodBinding (source)
open WhirSchedule (Geometry)
noncomputable section

/-- Agreement only on the mixed word at the actual challenge. -/
def Base (pr : Digest) (xs : Input) (a : Parent) (i : Instance) (old candidate : Cache)
    (eta : K) :=
  WhirForkCache.select pr xs candidate = a ∧
  sourceWord i old eta = sourceWord i candidate eta

def Extension (ctx : Digest) (round : ℕ) (final sample : Cache) (root : Digest) (b k : ℕ) :=
  extWord ctx round sample root b k = extWord ctx round final root b k

theorem extension_of_on (ctx : Digest) (round : ℕ) (final sample : Cache) (root : Digest)
    (b k : ℕ) (agree : On final sample (targets final root b)) :
    Extension ctx round final sample root b k :=
  WhirRootReader.word ctx round final sample root b k agree

variable {r b k d t g : ℕ} (ctx : Digest) (round : ℕ) (geo : Geometry b k d t g)

theorem linked (read : Read r) (final : Cache) (msg : Message) (pre : Input) (v : View r)
    (agree : Extension ctx (round+1) final (read (key round msg pre) v) msg.nextRoot b k) :
    dest ctx round geo read (key round msg pre) v =
      source geo.cert geo.limit geo.half (geo.params.2.1.trans (by decide)) geo.params.1
        (extWord ctx (round+1) final msg.nextRoot b k) := by
  unfold Extension at agree
  rw [dest,digest_eq,agree]

variable {n m : ℕ} [NeZero k] (pr : Digest) (pub : Public n m k) (read : Reader k)
variable {S R : Type} {step : S → OracleMachine.Command S R} {start : S} {q : ℕ}
    {a : Parent} {wire : Wire k} {o : Output k} {u : World}

theorem base_of_on (h : Accepted pr pub a wire step start q u o) {old : Cache}
    (clean : ¬ Collision (cache step start q u))
    (held : WhirCacheAgreement.All (WhirForkCache.commits pub.ctx a) old (cache step start q u))
    (mask : Safe old (cache step start q u) wire.root 15)
    (seen : On (cache step start q u) (read o.preEta (view pr o.preEta (prior pr pub) u))
      (required pr o.preEta (inst pub a wire (stage pub a wire o.batch o.lin o.fold) o.beta) old)) :
    Base pr o.preEta a (inst pub a wire (stage pub a wire o.batch o.lin o.fold) o.beta) old
      (read o.preEta (view pr o.preEta (prior pr pub) u)) o.eta := by
  let i := inst pub a wire (stage pub a wire o.batch o.lin o.fold) o.beta
  let candidate := read o.preEta (view pr o.preEta (prior pr pub) u)
  have sel := select pr clean (seed pr pub h) (seen _ (Finset.mem_insert_self ..))
  have fixed := WhirDigestReads.stable (inst := i) held mask
  have agree : On old candidate (needed i old) :=
    fun d hd x => (fixed d hd x).trans (seen d (Finset.mem_insert_of_mem hd) x)
  exact ⟨sel,WhirDigestReads.mixed_eq i o.eta agree⟩

theorem init (h : Accepted pr pub a wire step start q u o) (good : u ∉ bad)
    (len : o.post.length = WhirNonceOffsets.initial pr pub) {old : Cache}
    (seen : Base pr o.preEta a (inst pub a wire (stage pub a wire o.batch o.lin o.fold) o.beta) old
      (read o.preEta (view pr o.preEta (prior pr pub) u)) o.eta) :
    let data := stage pub a wire o.batch o.lin o.fold
    let i := inst pub a wire data o.beta
    (block pr pub read).init o.post (view pr o.post (requests pr pub) u) =
      (sourceWord i old o.eta,initialState i data o.beta o.eta) := by
  intro data i
  obtain ⟨sel,agree⟩ := seen
  have root : readRoot o.preEta = wire.root := by
    rw [← h.key,h.framed,WhirSharedPath.suffix,← List.append_assoc,WhirAuxMask.read_root]
    rfl
  have claim : readClaim o.preEta = extValue wire.mask := by
    rw [← h.key,h.framed,WhirSharedPath.suffix,← List.append_assoc,WhirAuxMask.read_claim]
    rfl
  obtain ⟨key,eta,priorEq⟩ := WhirInitialReplay.endView pr pub a h good len
  simp only [WhirFirstReader.block,key,eta,priorEq,atEta,sel,WhirInitialReplay.restored pr pub a h good,
    root,claim,state_eq pub a wire]
  exact Prod.ext agree.symm rfl

end
end FormalProof4FHE.HasteBoots.WhirDecodedReader
