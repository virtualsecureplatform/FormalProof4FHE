module
public import FormalProof4FHE.HasteBoots.WhirProbeObserved
public import FormalProof4FHE.HasteBoots.WhirProbeRound
public import FormalProof4FHE.HasteBoots.WhirProbeUnique
public import FormalProof4FHE.HasteBoots.WhirProbeSchedule

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirProbeBack
open WhirMainFold (Edge)
open WhirMainInner (Reader Round Readers schedule)
open WhirProbeChain (Connects Ends Chain)
open WhirProbeRound (Alpha Gamma)
open WhirJointQueries (queryInput)
open WhirProbeUnique (Unique)
open WhirStageReader (Spec)
open WhirMultiProof (Cache)
open WhirMerkleCache (cache)
open WhirMainProbe (cfg)
open WhirGoldFour (K)
open WhirCandidateLedger (Slot)
open WhirFoldTransfer WhirCosetEvaluation WhirPriorScalars
open WhirOodBinding (Root Node Ticket source attempt BlockTrace NextCheck cap put row)
open WhirSharedSumcheck (Shift State)
open WhirClassicalRounds (Certificate)
open WhirJointQueries (Log)
open WhirCosetFold (Block)
open Finset MeasureTheory InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open scoped Classical
noncomputable section

variable {S R : Type} {b k d r t g : ℕ} {agr : ℚ}
    (profile : Digest) (plan : Fin r → Request)
    (step : S → OracleMachine.Command S R) (start : S) (q : ℕ)


def Test (pick : Fin (q+1) → Log (S ⊕ R) → Attempt b k)
    (w : K) (d t g A : ℕ) (u : World) :=
  ∀ a : Attempt b k, 728 < (queryInput a.seed a.nonce t).length →
    covered step start q pick t a u →
    valid w d t g a u → A ≤ (sample w d a.word a.alpha a.target).card * 2^k

def reader (c : Edge S R q b k d t g) : Round S R q b k d :=
  ⟨⟨c.r,c.plan,c.read,c.states,c.msg⟩,c.dst,c.pick,c.shifts⟩

theorem connect (c : Edge S R q b k d t g) (u : World)
    (msg : c.msg = WhirPublicRounds.message)
    (ha : ∀ v, Unique step start c.profile q u (fun pre => c.dst pre v))
    (hb : Test step start q (fun i h => attempt c.dst (c.pick i h)) c.w d t g c.cert.A u)
    (hf : Alpha step start q c.profile (reader q c).toReader c.w k d c.cert.A u)
    (hj : Gamma step start q c.profile (reader q c) u) :
    ∀ x y, Connects step start q c u x y → y.ok → x.ok := by
  rintro x y ⟨ticket,e,long,hx,hy,run,checked⟩ endOk
  rw [msg] at run
  unfold Node.ok at endOk ⊢
  rw [hx]
  rw [hy] at endOk
  obtain ⟨i,near,ok⟩ := endOk
  obtain ⟨s,γ,receipt,tr,before,after⟩ := checked i near
  rw [← after] at ok
  obtain ⟨base,pts⟩ := hj i s γ tr ok
  obtain ⟨_,⟨post,done⟩,covered,draws,links⟩ := receipt
  obtain ⟨_,_,vars,size,⟨l,_,pt,claim⟩,_⟩ := id links
  have eq := WhirOodBinding.shift_eval size pts l
  rw [vars,pt,claim] at eq
  have sel := ha ticket.view ticket.pre post ticket.z done
    s.base.row (by rw [before]; exact near) ticket.y eq
  have same : ∀ j < 2^d, (attempt c.dst ticket).target j = s.base.row j := by
    simp only [attempt,sel]
    exact WhirOodBinding.represents_poly d s.base.row
  have ex := hf.1 _ _ draws _ (hb (attempt c.dst ticket) long
    (WhirOodBinding.coverage_target step start q c.dst c.pick covered)
    (WhirOodBinding.from_shift c.dst links pts same))
  have pulled := WhirOodBinding.pull c.cert c.limit c.half c.width c.pos ex same
  rw [before] at base pulled
  exact hf.2 _ _ _ _ _ run pulled base


theorem terminal (c : WhirOodBinding.Config b k d t g)
    (pick : Fin (q+1) → Log (S ⊕ R) → Attempt b k) (u : World)
    (msg : c.msg = WhirPublicRounds.message)
    (test : Test step start q pick c.w d t g c.cert.A u)
    (hf : Alpha step start q c.profile ⟨c.r,c.plan,c.read,c.states,c.msg⟩ c.w k d c.cert.A u) :
    ∀ x, Ends step start q pick c u x → x.ok := by
  rintro x ⟨a,e,long,hx,run,cover,draws,ok,eq⟩
  unfold Node.ok
  rw [hx]
  rw [msg] at run
  have ex := hf.1 _ _ draws _ (test a long cover ok)
  exact hf.2 _ _ _ _ a.target run
    (WhirOodBinding.pull c.cert c.limit c.half _ _ ex (fun _ _ => rfl)) eq

variable {p m : ℕ} (ctx pr : Digest) (grind : g = 17 ∨ g = 18)
    (base : Readers S R q) (spec : Spec p m)

def cost (q : ℕ) :=
  WhirProbeSchedule.price q + (WhirProbeUnique.cost q + WhirProbeRound.total q)

theorem sound :
    ∃ exc : Set World, law exc ≤ cost q ∧
    ∀ u ∉ exc, ∀ v,
      let a := cfg step ctx pr grind base spec (cache step start q u)
      Chain step start q pr grind a u (WhirMainInner.node pr grind a v) → WhirMainInner.Inner v := by
  obtain ⟨e,se,he⟩ := WhirProbeSchedule.all step start ctx pr grind base spec
  obtain ⟨f,sf,hf⟩ := WhirProbeUnique.all step start ctx pr grind base spec
  obtain ⟨j,sj,hj⟩ := WhirProbeRound.all step start pr ctx grind base spec
  refine ⟨e ∪ (f ∪ j),(measure_union_le _ _).trans
    (add_le_add se ((measure_union_le _ _).trans (add_le_add sf sj))),?_⟩
  intro u out v a run
  simp only [Set.mem_union,not_or] at out
  obtain ⟨t1,t2,t3,t4⟩ := he u out.1
  obtain ⟨o1,o2,o3⟩ := hf u out.2.1
  obtain ⟨a1,g1,a2,g2,a3,g3,a4⟩ := hj u out.2.2
  obtain ⟨y,z,l,x1,x2,x3,x4⟩ := run
  let c := schedule pr grind a
  apply WhirMainInner.recover pr grind a v
  apply connect step start q c.first u rfl (fun _ => o1) t1 a1 g1 _ _ x1
  apply connect step start q c.second u rfl (fun _ => o2) t2 a2 g2 _ _ x2
  apply connect step start q (WhirMainChecks.third pr grind a) u rfl (fun _ => o3) t3 a3 g3 _ _ x3
  exact terminal step start q c.last c.pick u rfl t4 a4 _ x4

end
end FormalProof4FHE.HasteBoots.WhirProbeBack
