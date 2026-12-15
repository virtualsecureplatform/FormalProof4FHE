module
public import FormalProof4FHE.HasteBoots.WhirCausalVerifier
public import FormalProof4FHE.HasteBoots.WhirStageWire

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirCausalStages
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open WhirStageWire (Shape Book Batch parser builder back plan)
open WhirCausalVerifier (setup Report program tail Guarantee)
open WhirForkVerifier (Wire Output)
open WhirAuxFork (Parent)
open WhirTerminalMachine (design)
open WhirLiftTerminal (Stage jobs)
open WhirLookupRegistration (Setup Prelude before)
open WhirSharedMachine (history)
open WhirRepresentative (step)
open WhirLiftFreeze (Source)
open WhirGkrCircuit (registered)
open WhirLocalMachine (enforce)
noncomputable section

/-- The public shape, stage and prefix reader must be fixed before sampling. -/
structure Plan (r : ℕ) where
  sh : Shape
  extra : ℕ
  t : ℕ
  book : Book sh extra r t
  j : Fin (t+1)
  len : ℕ
  read : Input → Batch r t

def Plan.degree {r : ℕ} (p : Plan r) := (p.book.parts p.j).degree
def Plan.Fits {r : ℕ} (p : Plan r) := r * (p.degree + p.t) ≤ 2^48

/-- A stage with no rows has no collision. Otherwise the two degrees
share a budget independently of the number of physical rows. -/
def Plan.DegreeBound {r : ℕ} (p : Plan r) := r = 0 ∨ p.degree + p.t ≤ 2^48

/-- A valid layout has at most one table per physical row. Either
public dimension can therefore discharge the cache group limit. -/
def Plan.Admissible {r : ℕ} (p : Plan r) (groups : ℕ) :=
  p.DegreeBound ∧ (groups ≤ 2^64 ∨ r ≤ 2^64)

theorem Plan.Fits.rows {r : ℕ} {p : Plan r} (fits : p.Fits) : r ≤ 2^48 := by
  have width := (p.book.parts p.j).width
  have positive : 0 < (p.book.parts p.j).degree := by
    apply Nat.pos_of_ne_zero
    intro zero
    rw [zero,zero_add] at width
    have dvd : 4+p.extra ∣ 1 := by rw [← width]; exact Nat.dvd_mul_left _ _
    have small := Nat.le_of_dvd (by decide : 0 < 1) dvd
    omega
  apply le_trans _ fits
  apply Nat.le_mul_of_pos_right
  exact positive.trans_le (Nat.le_add_right _ _)

theorem Plan.Fits.admissible {r g : ℕ} {p : Plan r} (fits : p.Fits) :
    p.Admissible g := by
  refine ⟨?_,Or.inr (fits.rows.trans (by decide))⟩
  by_cases empty : r = 0
  · exact Or.inl empty
  exact Or.inr ((Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero empty)).trans fits)

variable {s br ks : Setup} {n m k index g r gl gr rl rr : ℕ}
    (pow18 : Bool) (pr : Digest) [NeZero k] (q fuel attempts : ℕ)
    (mode : Prelude br ks index k) (stages : Parent → Stage br ks n m k) (ctx : Digest)
    (left : Source br gl rl 18 228 19 1) (right : Source ks gr rr 18 228 19 1)

def Safe (src : Source s g r 18 228 19 1) (p : Plan r) (u : World) :=
  let cfg := WhirFinalPath.Setup.build q (setup pow18 pr q stages ctx)
  WhirStageTrial.Safe src.groups (step k) (program pow18 pr q fuel attempts mode stages ctx) q
    pr ctx index cfg.first.toConfig (plan p.len p.read) (parser p.book p.j)
    (back p.sh pr) (builder pr p.book) u

theorem protect (src : Source s g r 18 228 19 1) (p : Plan r)
    (hq : q ≤ 2^46) (hg : g ≤ 2^64) (fits : p.DegreeBound) :
    ∃ e : Set World, law e ≤ (q : ENNReal) * (1 / 2^135) ∧
      ∀ u ∉ e, Safe pow18 pr q fuel attempts mode stages ctx src p u := by
  let cfg := WhirFinalPath.Setup.build q (setup pow18 pr q stages ctx)
  obtain ⟨e,sz,he⟩ := WhirStageTrial.safe src.groups (step k)
    (program pow18 pr q fuel attempts mode stages ctx) q pr ctx index cfg.first.toConfig
    (plan p.len p.read) (parser p.book p.j) (back p.sh pr) (builder pr p.book)
  exact ⟨e,sz.trans (WhirStageTrial.numeric q g r p.degree p.t (hq.trans (by decide)) hg fits),he⟩

theorem extra (hq : q ≤ 2^46) :
    WhirForkCache.budget q + ((q : ENNReal) * (1 / 2^135) + q * (1 / 2^135)) ≤
      (q : ENNReal) * (1 / 2^133) := by
  refine (add_le_add (WhirForkCache.numeric q (hq.trans (by decide))) le_rfl).trans ?_
  simp only [← mul_add]
  apply mul_le_mul_of_nonneg_left _ bot_le
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add,ENNReal.toReal_div,ENNReal.toReal_pow,
    ENNReal.toReal_one,ENNReal.toReal_ofNat]
  norm_num

def Both (l : Plan rl) (r : Plan rr) (bound : ENNReal) :=
    let prog := program pow18 pr q fuel attempts mode stages ctx
    ∃ exc : Set World, law exc ≤ bound ∧
      ∀ u ∉ exc, ∀ a p (o : Output k),
        (history (step k) q prog u).1 = .inr (some (a,p,o)) →
        Report (index := index) pow18 pr q fuel attempts stages ctx left right prog u a p o ∧
        WhirCacheAgreement.All (WhirForkCache.commits ctx a)
          (WhirCacheAgreement.oldAt (step k) prog q pr WhirSharedSumcheck.etaTag o.preEta u)
          (WhirMerkleCache.cache (step k) prog q u) ∧
        Safe pow18 pr q fuel attempts mode stages ctx left l u ∧
        Safe pow18 pr q fuel attempts mode stages ctx right r u

theorem extend (l : Plan rl) (r : Plan rr)
    (hq : q ≤ 2^46) (hn : q * n ≤ 2^140) (hl : gl ≤ 2^64) (hr : gr ≤ 2^64)
    (fl : l.DegreeBound) (fr : r.DegreeBound)
    (ok : Guarantee pow18 pr q fuel attempts mode stages ctx left right
      (WhirCausalVerifier.budget q n gl gr 19 1 (if pow18 then 18 else 17))) :
    Both pow18 pr q fuel attempts mode stages ctx left right l r (1 / 2^81) := by
  unfold Both
  intro prog
  obtain ⟨e,se,he⟩ := ok
  obtain ⟨f,sf,hf⟩ := WhirForkCache.sound pr ctx (step k) prog q
  obtain ⟨x,sx,hx⟩ := protect pow18 pr q fuel attempts mode stages ctx left l hq hl fl
  obtain ⟨y,sy,hy⟩ := protect pow18 pr q fuel attempts mode stages ctx right r hq hr fr
  refine ⟨e ∪ (f ∪ (x ∪ y)),(measure_union_le _ _).trans
    ((add_le_add se ((measure_union_le _ _).trans ((add_le_add sf
      ((measure_union_le _ _).trans (add_le_add sx sy))).trans (extra q hq)))).trans
        (WhirCausalVerifier.withStages q _ (by cases pow18 <;> decide) hq hn hl hr)),?_⟩
  intro u outside a p o hit
  simp only [Set.mem_union,not_or] at outside
  obtain ⟨ne,nf,nx,ny⟩ := outside
  exact ⟨he u ne a p o hit,WhirLookupGroups.held ctx (registered (design (jobs stages)))
    (before pr fuel attempts br ks mode) pr q fuel (tail pow18 pr q fuel stages ctx)
    u a p o (hf u nf) hit,hx u nx,hy u ny⟩

theorem localBound (l : Plan rl) (r : Plan rr)
    (hq : q ≤ 2^46) (hn : q * n ≤ 2^140) (hl : gl ≤ 2^64) (hr : gr ≤ 2^64)
    (fl : l.DegreeBound) (fr : r.DegreeBound) :
    Both pow18 pr q fuel attempts (enforce pr fuel attempts mode (jobs stages))
        stages ctx left right l r (1 / 2^81) :=
  extend pow18 pr q fuel attempts _ stages ctx left right l r hq hn hl hr fl fr
    (WhirCausalVerifier.localMachine pow18 pr q fuel attempts mode stages ctx left right hq)

theorem certified (l : Plan rl) (r : Plan rr)
    (hq : q ≤ 2^46) (hn : q * n ≤ 2^140) (hl : gl ≤ 2^64) (hr : gr ≤ 2^64)
    (fl : l.DegreeBound) (fr : r.DegreeBound)
    (cert : WhirPreludeCases.Certificate pr fuel attempts mode (jobs stages)) :
    Both pow18 pr q fuel attempts mode stages ctx left right l r (1 / 2^81) :=
  extend pow18 pr q fuel attempts mode stages ctx left right l r hq hn hl hr fl fr
    (WhirCausalVerifier.certified pow18 pr q fuel attempts mode stages ctx left right cert hq)

end
end FormalProof4FHE.HasteBoots.WhirCausalStages
