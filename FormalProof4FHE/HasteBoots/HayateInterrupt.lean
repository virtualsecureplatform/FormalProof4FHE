module
public import FormalProof4FHE.HasteBoots.HayateStops

@[expose] public section
/-!
# Stopping at the first sampler exception

The bad event is evaluated on the first run, before following any
retry branch. The scalar just before a reciprocal is reconstructed
from the address and the oracle outside the current round. This
bound needs neither a valid commitment nor any later checks. All
slots can be charged, so the index of a failed draw can be adaptive.
-/
namespace FormalProof4FHE.HasteBoots.HayateInterrupt

open HayateOrder (Transcript)
open HayateAddress (Leaf Schedule)
open HayateProfiles (Tape)
open HayateGoldSix (K)
open HayateQuantumFold (scalar)
open HayateStops (stop short)
open HayateFiatShamir (success conditioned covered outside)
open Quantum
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 1024

variable {D : Type} {W : QReg → Type} {bs : List Bool} (t : Transcript D W bs)

def previous (i : Fin bs.length) (f : D → Tape) (l : Leaf W) : K :=
  scalar ((t.history f l i.val).getLastD 0)

theorem adjacent (i j : Fin bs.length) (next : i.val = j.val+1) (f : D → Tape) (l : Leaf W) :
    previous t i f l = scalar (f (t.query j f l)) := by
  rw [previous,next,t.step]
  simp

def decode (i : Fin bs.length) (f : D → Tape) (z : D) : K :=
  if h : t.schedule.possible (fun _ _ => True) i f z then
    previous t i h.choose.1 h.choose.2 else 0

def bad (i : Fin bs.length) (f : D → Tape) (z : D) : Tape → Prop :=
  stop (decode t i (t.schedule.frozen i f) z)

theorem stable (i : Fin bs.length) (f g : D → Tape)
    (same : ∀ z, ¬ t.schedule.domain i z → f z = g z) : bad t i f = bad t i g := by
  have h : t.schedule.frozen i f = t.schedule.frozen i g := by
    funext z
    by_cases hz : t.schedule.domain i z
    · simp [Schedule.frozen,HayateFiatShamir.refresh,hz]
    · simp [Schedule.frozen,HayateFiatShamir.refresh,hz,same z hz]
  unfold bad
  rw [h]

/-- Only the tuple hash immediately preceding a reciprocal has to be
    recoverable. Other transitions may cross a child-seed boundary. -/
def preserves (i j : Fin bs.length) (f : D → Tape) (l : Leaf W) :=
  ∀ g a, (∀ z, t.tag z ≠ some i → f z = g z) → t.query i f l = t.query i g a →
    t.query j f l = t.query j g a

theorem within (keep : t.extendsPrefix) (i j : Fin bs.length) (lt : j < i)
    (f : D → Tape) (l : Leaf W) : preserves t i j f l := by
  intro g a _ eq
  have h := keep i j lt f g l a _ _ eq
  rw [t.take f l _ _ lt.le i.isLt.le,t.take g a _ _ lt.le i.isLt.le] at h
  exact h

theorem reached (i j : Fin bs.length) (next : i.val = j.val+1) (f : D → Tape) (l : Leaf W)
    (keep : preserves t i j f l) :
    bad t i f (t.query i f l) = stop (scalar (f (t.query j f l))) := by
  have same : ∀ z, ¬ t.schedule.domain i z → t.schedule.frozen i f z = f z := outside _ _ _
  have existsLeaf : t.schedule.possible (fun _ _ => True) i (t.schedule.frozen i f)
      (t.query i f l) := ⟨(f,l),trivial,same,rfl⟩
  have stable : ∀ z, t.tag z ≠ some i → f z = existsLeaf.choose.1 z :=
    fun z hz => (same z hz).symm.trans (existsLeaf.choose_spec.2.1 z hz)
  have eq := keep _ _ stable existsLeaf.choose_spec.2.2
  have prev : ¬ t.schedule.domain i (t.query j f l) := by
    change t.tag (t.query j f l) ≠ some i
    rw [HayateOrder.Transcript.query,t.tagged]
    intro e
    have h := Option.some.inj e
    omega
  rw [bad,decode,dite_eq_left existsLeaf,adjacent t i j next,← eq,← stable _ prev]

def interrupted (f : D → Tape) (l : Leaf W) :=
  ∃ i, bad t i f (t.query i f l) (f (t.query i f l))

theorem incomplete (f : D → Tape) (l : Leaf W) (i : Fin bs.length)
    {n : ℕ} (bound : n ≤ 548) (fail : HayateTape.read n (f (t.query i f l)) = none) :
    interrupted t f l :=
  ⟨i,Or.inl (HayateStops.shortage bound fail)⟩

theorem retried (f : D → Tape) (l : Leaf W) (i j : Fin bs.length) (next : i.val = j.val+1)
    (keep : preserves t i j f l) {d m : ℕ} {T : HayateLookup.Rows K m d} (cols : d ≤ 2)
    (legal : ∀ a b, HayateStops.small (T a b))
    (retry : HayateLookup.rejected T (scalar (f (t.query j f l))) (scalar (f (t.query i f l)))) :
    interrupted t f l := by
  refine ⟨i,?_⟩
  rw [reached t i j next f l keep]
  exact HayateStops.reciprocal cols legal retry

theorem total {n : ℕ} (size : n ≤ 2^18) :
    (∑ _i : Fin n, 1/(2:ℝ)^318) ≤ 1/(2:ℝ)^(169+131) := by
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hn : (n : ℝ) ≤ 2^18 := by exact_mod_cast size
  exact (mul_le_mul_of_nonneg_right hn (by positivity : (0:ℝ) ≤ 1/2^318)).trans (by norm_num)

theorem price [Fintype D] [DecidableEq D] {L : LocalSig} {B : QReg}
    (I : L.Interp) (adv : QuantumComp L (qromBatchSpec D Tape) W B) (ρ : SubState B)
    {q Q : ℕ} (hq : adv.IsTotalQueryBound q) (hQ : adv.IsPointBound Q)
    (qt : q ≤ 2^64) (qt' : Q ≤ 2^64) (prior : t.schedule.causal)
    (size : bs.length ≤ 2^18) :
    success I adv ρ (interrupted t) ≤ ENNReal.ofReal (1/(2:ℝ)^169) := by
  let hit := fun i f l => bad t i f (t.query i f l) (f (t.query i f l))
  refine (covered I adv ρ _ hit ?_).trans
    (le_trans ?_ (HayateReplay.scaled qt qt' 169 (total size)))
  · exact fun _ _ h => h
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  exact conditioned I adv ρ hq hQ _ (bad t i) (t.query i) (t.schedule.inside i)
    (prior i) (stable t i) (by positivity) (by norm_num)
    (fun _ _ => HayateStops.rate _)

end
end FormalProof4FHE.HasteBoots.HayateInterrupt
