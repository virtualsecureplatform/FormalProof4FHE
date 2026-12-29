module
public import FormalProof4FHE.HasteBoots.HayateCandidates
public import FormalProof4FHE.HasteBoots.HayateChecks

@[expose] public section
/-!
# Sumcheck and fold transfer use the same scalar response

At a scalar step the test covers the layer exception and every
quadratic discrepancy on the source list. The message and the list
are available before the response. The candidate used at the end of
the round can be chosen after all the responses.
-/
namespace FormalProof4FHE.HasteBoots.HayateSumcheck

open HayateGoldSix (K)
open HayateProfiles (Tape)
open HayateCandidates HayateChecks WhirAgreement WhirSharedSumcheck
open HayateQuantumFold (scalar)
open WhirAuxLinear (trap)
open Polynomial
open scoped Classical
noncomputable section

set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

abbrev Message := Fin 3 → K

structure Claim where
  weights : Row
  sigma : K

namespace Claim

def correct (c : Claim) (n : ℕ) (a : Row) :=
  dot (2^n) a c.weights = c.sigma

def holds (c : Claim) {n : ℕ} (s : Book n) :=
  ∃ p ∈ s.list, c.correct n (row n p)

def next (c : Claim) (msg : Message) (z : K) : Claim :=
  ⟨fold c.weights z,horner msg z⟩

def gap (c : Claim) (d : ℕ) (a : Row) (msg : Message) :=
  honest (2^d) a c.weights - msg

theorem congr (c : Claim) (d : ℕ) {a v : Row} (h : ∀ i < 2^d, a i = v i)
    (ok : c.correct d a) : c.correct d v := by
  unfold correct at *
  rw [← ok]
  exact Finset.sum_congr rfl (fun i hi => by rw [h i (Finset.mem_range.mp hi)])

theorem prev (c : Claim) (n : ℕ) (msg : Message) (z : K) (a : Row)
    (eq : boolean msg = c.sigma) (clean : ¬ trap (c.gap n a msg) z)
    (ok : (c.next msg z).correct n (fold a z)) : c.correct (n+1) a := by
  have h : WhirAuxLinear.combine (c.gap n a msg) z = 0 := by
    rw [gap,difference,← horner_eq,← horner_eq,eval_fold,sub_eq_zero]
    exact ok
  have same : honest (2^n) a c.weights = msg :=
    sub_eq_zero.mp (funext (WhirAuxLinear.recover _ _ clean h))
  rw [← same,endpoints,← pow_succ'] at eq
  exact eq

end Claim

variable {n j d k : ℕ} {I : Type}
  (C : I → Submodule K (Fin n → K)) (s : Book j)

def risk (c : Claim) (d : ℕ) (eval : K[X] → Row)
    (msg : Message) (v : Cube (k+1) → Fin n → K) (z : K) :=
  layerBad C (base v) (delta v) z ∨ s.anyBad (fun p => trap (c.gap d (eval p) msg)) z

theorem either_le {Y : Type} [Fintype Y] (joint left right : Y → Prop)
    (cover : ∀ z, joint z → left z ∨ right z) :
    (Finset.univ.filter joint).card ≤
      (Finset.univ.filter left).card + (Finset.univ.filter right).card := by
  refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
  intro z hz
  simpa only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    using cover z (Finset.mem_filter.mp hz).2

theorem risk_count {E : ℕ} (line : Line C E) (size : E ≤ 2^74)
    (c : Claim) (d : ℕ) (eval : K[X] → Row) (msg : Message) (v : Cube (k+1) → Fin n → K) :
    (Finset.univ.filter (risk C s c d eval msg v)).card ≤ 2^75 := by
  have l := (layer_bound line (base v) (delta v)).trans size
  have r := s.anyBad_count (fun p => trap (c.gap d (eval p) msg)) 2
    (fun _ _ => WhirAuxLinear.count _)
  exact (either_le _ _ _ (fun _ e => e)).trans ((Nat.add_le_add l r).trans (by decide))

def test {E : ℕ} (line : Line C E) (size : E ≤ 2^74)
    (c : Claim) (d : ℕ) (eval : K[X] → Row) (msg : Message) (v : Cube (k+1) → Fin n → K) : Test :=
  Test.field _ ((risk_count C s line size c d eval msg v).trans (by decide))

abbrev Messages (k : ℕ) := Fin k → Message
abbrev Bytes (k : ℕ) := Fin k → Tape

def endClaim : (k : ℕ) → Claim → Messages k → Bytes k → Claim
  | 0, c, _, _ => c
  | k+1, c, msg, raw => endClaim k (c.next (msg 0) (scalar (raw 0))) (Fin.tail msg) (Fin.tail raw)

def challenges (raw : Bytes k) : Fin k → K := fun i => scalar (raw i)

variable (log : Log) (d : ℕ)

/-- The list and all previously folded entries must be bound to the
    input that selects the next scalar. -/
def checked : (k : ℕ) → (K[X] → Row) → (Cube k → Fin n → K) → Claim → Messages k → Bytes k → Prop
  | 0, _, _, _, _, _ => True
  | k+1, eval, v, c, msg, raw =>
    let z := scalar (raw 0)
    boolean (msg 0) = c.sigma ∧
    log (raw 0) (draw (risk C s c (d+k) eval (msg 0) v)) ∧
    checked k (fun p => fold (eval p) z) (reduce v z)
      (c.next (msg 0) z) (Fin.tail msg) (Fin.tail raw)

theorem backward (safe : Safe log) (k : ℕ) (eval : K[X] → Row) (v : Cube k → Fin n → K)
    (c : Claim) (msg : Messages k) (raw : Bytes k)
    (pass : checked C s log d k eval v c msg raw) :
    challenges raw ∉ tensorBad C k v ∧
    ∀ p ∈ s.list, (endClaim k c msg raw).correct d
        (folds (List.ofFn (challenges raw)) (eval p)) → c.correct (d+k) (eval p) := by
  induction k generalizing eval c with
  | zero =>
    refine ⟨HayateQuantumFold.clean _ 0 _ _ Fin.elim0 trivial (fun i => Fin.elim0 i),?_⟩
    intro _ _ h
    simpa only [endClaim,List.ofFn_zero,folds, Nat.add_zero] using h
  | succ k ih =>
    rw [checked] at pass
    obtain ⟨eq,receipt,rest⟩ := pass
    have avoid := safe.scalar receipt
    have nxt := ih _ _ _ _ _ rest
    constructor
    · intro hit
      exact nxt.1 (descend C v (challenges raw) hit (fun e => avoid (Or.inl e)))
    · intro p hp ok
      rw [List.ofFn_succ, folds, endClaim] at ok
      have earlier := nxt.2 p hp ok
      rw [← Nat.add_assoc]
      exact c.prev _ (msg 0) (scalar (raw 0)) _ eq (fun e => avoid (Or.inr ⟨p,hp,e⟩)) earlier

end
end FormalProof4FHE.HasteBoots.HayateSumcheck
