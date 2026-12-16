module
public import FormalProof4FHE.HasteBoots.WhirCausalTrial

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirTrialReplay
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirCausalTrial (Probe Packet Covered observe)
open WhirJointQueries (Log Seed Nonce powInput queryInput seedPhase)
open WhirSharedMachine (seen history first)
open WhirMerkleCache (past stable prefix_seen)
open WhirStoppedCache (before frozenCache)
open WhirSeedPrefix (key bad)
open WhirSeedTiming (Issued counts)
open WhirTicketReplay (beforeSeed)
open WhirFoldTransfer (Attempt)
open WhirKeyCache (Selectors Decoded decode)
open WhirHistoryView (Consistent)
open scoped Classical
noncomputable section

variable {S R : Type} (step : S → OracleMachine.Command S R) (start : S)
    (q : ℕ) {t b k : ℕ} {u : World} {s : Seed} {n : Nonce}

theorem prior (tr : Transcript) (w : World) :
    beforeSeed (seedPhase tr w).run.1.2.input = tr.input := by
  have sub : tr.input <+: (seedPhase tr w).run.1.2.input := WhirBlockAccess.bytes _ _ _ _
  rw [beforeSeed,seedPhase,WhirNonceOffsets.bytes,Nat.add_sub_cancel]
  exact (List.prefix_iff_eq_take.mp sub).symm

def anchor (s : Seed) (x : Input) :=
  if x.length = 51 then key ⟨beforeSeed s.2.input,s.2.profile⟩ else x

theorem input {h : Log (S ⊕ R)} {x : Input} (hit : first step h = some x) :
    WhirFirstTouch.input step h.1 = x := by
  unfold first at hit
  unfold WhirFirstTouch.input
  cases e : CausalSeedExposure.request step h.1 with
  | none => simp [e] at hit
  | some r =>
    cases r <;> simp [e] at hit ⊢ <;> exact hit.2

theorem minimum (stop : ℕ → Log (S ⊕ R) → Prop) {i : ℕ}
    (h : stop i (history step i start u)) : WhirMerkleCache.cut step start stop q u ≤ i :=
  Nat.find_min' (WhirMerkleCache.exists_cut step start stop q u) (.inr h)

variable (pr ctx : Digest)

theorem identify {i : Fin q} (safe : u ∉ bad step start q 32)
    (origin : Issued step start q s u) (profile : s.2.profile = pr)
    (num : counts t) (h : Probe step start i t s n u) :
    let x := WhirFirstTouch.input step (history step i start u).1
    let y := anchor s x
    WhirAttemptReceipt.read step pr t (WhirCompletion.full step start i t u) = (s,n) ∧
    beforeSeed s.2.input <+: y ∧ seen step y q start u = true ∧ before step start q y u ≤ i := by
  obtain ⟨tr,long,rfl,hit⟩ := origin
  let s := (seedPhase tr u).run.1
  intro x y
  have valid := WhirAttemptKey.valid tr u
  have probe : x = powInput s n ∨ x = queryInput s n t :=
    h.imp (input step) (fun e => input step e.1)
  obtain ⟨ng,nc⟩ := not_or.mp safe
  have early (pow : x = powInput s n) := WhirSeedPrefix.earlier_seed step start q
    (i := i) (n := n) ng hit pow
  constructor
  · have data : WhirAttemptReceipt.restore t (WhirCompletion.full step start i t u).2
        x s.1 n = s.2.input :=
      WhirAttemptReceipt.restored valid probe (fun pow =>
        WhirSeedPrefix.identified step start q 32 le_rfl nc i.isLt.le (early pow)
          (Or.inr (WhirSeedTiming.domain long num)))
    have eq : WhirFirstTouch.pick step t (WhirCompletion.full step start i t u) = (s.1,n) :=
      WhirAttemptKey.decoded valid probe
    change s.2.profile = pr at profile
    simp only [WhirAttemptReceipt.read,eq,← profile]
    change ((s.1,⟨WhirAttemptReceipt.restore t _ x s.1 n,s.2.profile⟩),n) = (s,n)
    rw [data]
  rcases h with p|⟨p,next⟩
  · have pow : x = powInput s n := input step p
    have yy : y = key tr := by
      unfold y anchor
      rw [pow,ite_eq_left (WhirSharedShake.short s valid.1 n),prior]
      rfl
    rw [yy,prior]
    refine ⟨List.prefix_append _ _,hit,?_⟩
    obtain ⟨j,hj⟩ := WhirSharedMachine.first_observation step _ i start u (early pow)
    exact (minimum step start q (fun _ h => first step h = some (key tr)) hj).trans j.isLt.le
  · have query : x = queryInput s n t := input step p
    have yy : y = queryInput s n t := by
      unfold y anchor
      rw [query,ite_eq_right (WhirSharedShake.long s n t).ne']
    rw [yy,prior]
    refine ⟨?_,prefix_seen step start i.isLt u _ next,?_⟩
    · exact (WhirBlockAccess.bytes tr (utf8 "WHIR PoW seed v1") 32 u).trans
        ((List.prefix_append _ _).trans (List.prefix_append _ _))
    · exact minimum step start q (fun _ h => first step h = some (queryInput s n t)) p

/-- Recover only a past already determined by the observation packet. -/
def representative (i : ℕ) (h : Log (S ⊕ R)) : World :=
  if found : ∃ v, (past step start i v).run = h then found.choose else fun _ => 0

theorem stopped {i : ℕ} {x : Input} (le : before step start q x u ≤ i) :
    frozenCache step start q x (representative step start i (past step start i u).run) =
      frozenCache step start q x u := by
  have ex : ∃ v, (past step start i v).run = (past step start i u).run := ⟨u,rfl⟩
  rw [representative,dite_eq_left ex]
  have eq : before step start q x ex.choose = before step start q x u :=
    WhirMerkleCache.cut_stable step start _ q i u ex.choose ex.choose_spec le
  rw [frozenCache,frozenCache,eq]
  exact (stable step start le u ex.choose ex.choose_spec).2

abbrev Build (b k : ℕ) := Seed → Nonce → Decoded → World → Attempt b k

variable (sel : Selectors) (build : Build b k)

def pick (t i : ℕ) (p : Packet (S ⊕ R)) :=
  let log := (p.2.1,WhirCompletion.strip p.2.2)
  let pair := WhirAttemptReceipt.read step pr t log
  let x := anchor pair.1 (WhirFirstTouch.input step log.1)
  let old := frozenCache step start q x (representative step start i p.1)
  build pair.1 pair.2 (decode pr ctx sel x old) (WhirHistoryView.replay p.2.2)

theorem covered {a : Attempt b k} (safe : u ∉ bad step start q 32)
    (good : u ∉ WhirTotalView.bad)
    (origin : Issued step start q a.seed u) (profile : a.seed.2.profile = pr)
    (num : counts t) (seenPow : WhirFirstTouch.Seen (history step q start u).2 a.seed a.nonce)
    (recover : ∀ x, beforeSeed a.seed.2.input <+: x → seen step x q start u = true →
      let old := frozenCache step start q x u
      ∀ᶠ m in Filter.atTop, ∀ v, Consistent (WhirCompletion.pool m u) v →
        build a.seed a.nonce (decode pr ctx sel x old) v = a) :
    Covered step start q (pick step start q pr ctx sel build t) t a u := by
  obtain ⟨i,fresh,probe⟩ := WhirCausalTrial.locate step start q t seenPow
  obtain ⟨eq,pref,hit,le⟩ := identify step start q pr safe origin profile num probe
  refine ⟨i,fresh,probe,?_⟩
  filter_upwards [recover _ pref hit] with m ok
  change pick step start q pr ctx sel build t i
    ((past step start i u).run,WhirCompletion.ticket step start i t m u) = _
  unfold pick
  dsimp only
  rw [WhirTicketReplay.stripped step start i t m u,eq]
  dsimp only
  rw [show (WhirCompletion.ticket step start i t m u).1 = (history step i start u).1 from rfl,
    stopped step start q le]
  exact ok _ (WhirTicketReplay.replayed step start i t m good)

end
end FormalProof4FHE.HasteBoots.WhirTrialReplay
