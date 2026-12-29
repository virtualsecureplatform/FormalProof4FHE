module
public import FormalProof4FHE.HasteBoots.HayateShift

@[expose] public section
/-!
# Backward soundness of the unmasked scalar WHIR verifier

This is the algebraic verifier on received words. Each log entry
identifies an event at the corresponding tagged oracle input. A checked
transcript includes the root openings as full, fixed words for analysis.
Relating this view to the byte-level commitment verifier is separate.

After the last query, acceptance implies a correct claim on the last
list. At each previous root the shift recovers all ordered replies,
the out-of-domain value identifies a single candidate, and the coset
test pulls that candidate back through the scalar sumchecks.
-/
namespace FormalProof4FHE.HasteBoots.HayateWhir

open HayateGoldSix (K)
open HayateProfiles (Tape root half_root)
open HayateFold (Params)
open HayateCandidates HayateChecks HayateSumcheck HayateShift
open HayateQuantumFold (firstBytes scalar)
open WhirCosetEvaluation (domain inverses)
open WhirFoldTransfer (sample vertices)
open WhirClassicalRounds (indexBits factor draws)
open NativeIndexRequest (typedDraws)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open HayateFiatShamir (success)
open Quantum Polynomial
open scoped Classical ENNReal
noncomputable section

set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option exponentiation.threshold 1024

structure Frame (b k d t : ℕ) where
  agr : ℚ
  params : Params b k d agr
  nonneg : 0 ≤ agr
  power : agr^t ≤ (1:ℚ) / ((2^268 : ℕ) : ℚ)
  fits : t ≤ 576
  word : Word b k
  msg : Messages k
  small : d ≤ 18

structure Round (b k d t : ℕ) extends Frame b k d t where
  raw : Bytes k
  query : Tape

/-- The exact fold width, query count, interpolation certificate
    and agreement fraction for either role in any PQ128 schedule. -/
def scheduled (prof : Protocol16BlowupProfile) (role : Bool)
    (i : Fin (HayateProfiles.rounds prof role)) :
    let s := HayateRounds.schedule prof true role
    let k := factor s i
    Word (indexBits s i) k → Messages k →
      Frame (indexBits s i) k (s.roundVars i - k) (draws s i) :=
  fun v msg => ⟨_, HayateFold.params prof true role i,
    (HayateFold.sizes prof true role i).2.2.2, HayateProfiles.draws_bound prof role i,
    ((HayateProfiles.shape prof role).2 i).2, v,msg,
    (Nat.sub_le _ _).trans ((show ∀ i : Fin (HayateProfiles.rounds prof role),
       (HayateRounds.schedule prof true role).roundVars i ≤ 18 by
       cases prof <;> cases role <;> decide +kernel) i)⟩

variable {b k d t n : ℕ} {log : Log}

namespace Round
variable (r : Round b k d t)

def book := source r.params r.word

def state (c : Claim) := endClaim k c r.msg r.raw

def mask (target : Row) :=
  sample (root (b+k)) d r.word (challenges r.raw) target

def queryTest (target : Row) : Test :=
  Test.query ((Nat.le_add_right b k).trans r.params.fits) r.fits
    r.nonneg r.power (r.mask target)

def passed (log : Log) (c : Claim) :=
  checked (r.params.relation (root (b+k))) r.book log d k (row (d+k))
    (vertices (inverses (root (b+k)) k) r.word) c r.msg r.raw

/-- The receiving test is available for every step of this round. -/
theorem line :
    WhirAgreement.Line (r.params.relation (root (b+k))) (HayateFold.cost (b+k)-1) :=
  r.params.line HayateFold.sextic HayateQuantumFold.two (half_root r.params.pos r.params.width)

theorem pullback (safe : Safe log) {c : Claim} (pass : r.passed log c)
    (target : Row) (known : log r.query (r.queryTest target).bad)
    (hits : HayateQuery.hits (r.mask target) (firstBytes r.fits r.query))
    (ok : (r.state c).correct d target) : c.holds r.book := by
  obtain ⟨clean,back⟩ := HayateSumcheck.backward _ _ _ _ safe _ _ _ _ _ _ pass
  have close : WhirFoldTransfer.close (root (b+k)) d r.params.minHits
      r.word (challenges r.raw) target := by
    by_contra miss
    have frac := r.params.far HayateQuantumFold.two (half_root r.params.pos r.params.width)
      r.word _ clean target miss
    exact safe _ _ known ⟨frac,hits⟩
  obtain ⟨p,hp,e⟩ := pull _ _ close
  exact ⟨p,hp,back p hp ((r.state c).congr _ e ok)⟩

def terminal (log : Log) (c : Claim) (target : Row) :=
  r.passed log c ∧ log r.query (r.queryTest target).bad ∧
  HayateQuery.hits (r.mask target) (firstBytes r.fits r.query) ∧ (r.state c).correct d target

theorem finish (safe : Safe log) {c : Claim} {target : Row}
    (ok : r.terminal log c target) : c.holds r.book :=
  r.pullback safe ok.1 target ok.2.1 ok.2.2.1 ok.2.2.2

def index (j : Fin t) := typedDraws b t (firstBytes r.fits r.query) j

def points (z y : K) : Points t :=
  ⟨Fin.cons z (fun j => domain (root (b+k) ^ (2^k)) b (r.index j)),
    Fin.cons y (fun j => WhirCosetFold.fold
      (inverses (root (b+k)) k (r.index j)) k (r.word (r.index j)) (challenges r.raw))⟩

/-- The destination book and out-of-domain reply determine the
    agreement set before the draw. -/
def edge (log : Log) (c : Claim) (dest : Book d) (z : Tape) (y : K) (g : Tape) :=
  r.passed log c ∧ log z (draw dest.clash) ∧
  log r.query (r.queryTest (row d (dest.select (scalar z) y))).bad ∧
  log g (draw ((r.points (scalar z) y).risk (r.state c) dest))

def advance (c : Claim) (z : Tape) (y : K) (g : Tape) :=
  (r.points (scalar z) y).shifted (r.state c) d (scalar g)

theorem back (safe : Safe log) {c : Claim} {dest : Book d} {z : Tape} {y : K} {g : Tape}
    (check : r.edge log c dest z y g) (later : (r.advance c z y g).holds dest) :
    c.holds r.book := by
  obtain ⟨pass,seen,query,shift⟩ := check
  obtain ⟨p,hp,ok⟩ := later
  have ⟨base,all⟩ := (r.points (scalar z) y).unshift (r.state c) hp safe shift ok
  have ev : p.eval (scalar z) = y := by simpa only [points,Fin.cons_zero] using all 0
  rw [dest.unique hp (safe.scalar seen) ev] at query
  apply r.pullback safe pass _ query _ base
  apply (HayateQuery.hits_iff _ _).mpr
  intro j
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  rw [evaluate p (dest.degree p hp)]
  simpa only [points,Fin.cons_succ,index] using all j.succ

end Round

/-- Later rounds may depend on all earlier answers. Each link shares
    the same destination list and updated claim with the next round. -/
inductive Chain (log : Log) : {n : ℕ} → Claim → Book n → Prop
  | last {b k d t : ℕ} (r : Round b k d t) (c : Claim) (target : Row)
      (pass : r.terminal log c target) : Chain log c r.book
  | next {b k d t : ℕ} (r : Round b k d t) (c : Claim) (dest : Book d)
      (z : Tape) (y : K) (g : Tape) (check : r.edge log c dest z y g)
      (later : Chain log (r.advance c z y g) dest) : Chain log c r.book

theorem recover (safe : Safe log) {c : Claim} {s : Book n} (pass : Chain log c s) :
    c.holds s := by
  induction pass with
  | last r _ _ hp => exact r.finish safe hp
  | next r _ _ _ _ _ check _ ih => exact r.back safe check ih

theorem quantum {D X S : Type} [Fintype D] [DecidableEq D]
    {L : LocalSig} {W : QReg → Type} {A : QReg} {u : ℕ}
    (plan : Plan D X S W u) (I : L.Interp)
    (adv : QuantumComp L (qromBatchSpec D Tape) W A) (ρ : SubState A)
    {q Q : ℕ} (hq : adv.IsTotalQueryBound q) (hQ : adv.IsPointBound Q)
    (qt : q ≤ 2^64) (qt' : Q ≤ 2^64) (len : u ≤ 64) :
    success I adv ρ (fun f x => ∃ (n : ℕ) (c : Claim) (s : Book n),
      Chain (plan.log f x) c s ∧ ¬ c.holds s) ≤ ENNReal.ofReal (1 / (2:ℝ)^130) := by
  apply plan.transfer I adv ρ hq hQ qt qt' len
  rintro f x ⟨_,_,_,pass,bad⟩ safe
  exact bad (recover safe pass)

end
end FormalProof4FHE.HasteBoots.HayateWhir
