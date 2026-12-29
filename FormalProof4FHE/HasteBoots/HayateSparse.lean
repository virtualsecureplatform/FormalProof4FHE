module
public import FormalProof4FHE.HasteBoots.HayateBundles
public import FormalProof4FHE.HasteBoots.HayateQuantumBatchFold

@[expose] public section
/-!
# Sparse reductions against a list of possible row tuples

The terminal row vector may identify a tuple after the variable
challenges. At each earlier challenge we take the union over the
entire list determined by the received words. The public equations
are independent of the candidate used to analyze the replay.
-/
namespace FormalProof4FHE.HasteBoots.HayateSparse

open HayateGoldSix (K)
open HayateProfiles (Tape)
open HayateQuantumFold (scalar)
open HayateChecks (Log Safe draw)
open HayateBundles HayateBatchFold HayateQuantumBatchFold
open HayateCandidates (row)
open HayateCandidates.Book (unionRisk union_count)
open HayateOpening (dot_weights weights)
open WhirBooleanRows (weight)
open WhirBatchFold (Bank)
open Finset
open scoped Classical
noncomputable section

set_option maxHeartbeats 1400000
set_option maxRecDepth 16000

structure Trace (d s m r q w : ℕ) where
  req : Requests K s m r q w
  sent : Fin d → K × K
  opened : Fin r → K
  raw : Fin (d+2) → Tape

variable {n d s m r q w : ℕ}

theorem loss_count {F : Type} [Field F] [Fintype F]
    (i : Fin (d+2)) (test : Test F m q w) :
    (univ.filter (loss i test)).card ≤ degree m q w i := by
  have h := loss_rate i test
  unfold HayateFiatShamir.rate at h
  exact_mod_cast (div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < Fintype.card F)).mp h

namespace Trace
variable (p : Trace d s m r q w)

def packet (v : Bank K r) : Packet K d s m r q w := ⟨p.req,v,p.sent,p.opened⟩

def answers (x : Fin (d+2) × Test K m q w) := scalar (p.raw x.1)

def read (v : Bank K r) := (verifier mark).run p.answers (start (p.packet v))

def finalState := p.read 0 (d+2)

theorem shape (v : Bank K r) (l : ℕ) (hl : l ≤ d+2) :
    (p.read v l).toPacket = p.packet v ∧ (p.read v l).xs.length = l-2 :=
  replay_shape mark p.answers (p.packet v) l hl

private theorem step_packet (v : Bank K r) (i : Fin (d+2))
    (a : State K d s m r q w) (h : a.toPacket = p.packet 0) (x : K) :
    step i {a with toPacket := p.packet v} x =
      {step i a x with toPacket := p.packet v} := by
  obtain ⟨f,γ,ρ,xs,c⟩ := a
  change f = _ at h
  subst f
  unfold step
  split
  · rfl
  · split <;> rfl

theorem public_state (v : Bank K r) (l : ℕ) (hl : l ≤ d+2) :
    p.read v l = {p.read 0 l with toPacket := p.packet v} := by
  induction l with
  | zero => rfl
  | succ l ih =>
    have h := ih (by omega)
    have eq := (p.shape 0 l (by omega)).1
    unfold read at *
    rw [(verifier mark).run_step _ _ ⟨l,hl⟩,(verifier mark).run_step _ _ ⟨l,hl⟩,h]
    exact p.step_packet v ⟨l,hl⟩ _ eq (scalar (p.raw ⟨l,hl⟩))

theorem final_shape : p.finalState.toPacket = p.packet 0 ∧ p.finalState.xs.length = d := by
  simpa only [finalState,Nat.add_sub_cancel] using p.shape 0 (d+2) le_rfl

def rows (u : Tuple r) : Bank K r := fun i => row d (u i)

def valid (u : Tuple r) := ∀ i j, p.req.claims i j = p.req.values (rows (d := d) u) d i j

def openedAt (u : Tuple r) := ∀ j, weight d (weights p.finalState.xs) (u j) = p.opened j

theorem finish_at (u : Tuple r) (check : p.finalState.check) (ok : p.openedAt u) :
    ¬active (d+2) (p.read (rows (d := d) u) (d+2)) := by
  rw [p.public_state _ _ le_rfl]
  apply finish
  · unfold State.check at check
    rw [p.final_shape.1] at check
    exact check
  funext j
  have hl := p.final_shape.2
  have hw := dot_weights (rows (d := d) u) j p.finalState.xs
  rw [hl] at hw
  exact (ok j).symm.trans hw

variable (a : Code n d) (ys : Matrix n r)

def risk (i : Fin (d+2)) := unionRisk (a.list ys) (fun u =>
  loss i (mark i (p.read (rows (d := d) u) i.val)))

theorem count (i : Fin (d+2)) :
    (univ.filter (p.risk a ys i)).card ≤ 2^35 * degree m q w i :=
  (union_count _ _ _ (fun _ _ => loss_count _ _)).trans (Nat.mul_le_mul_right _ (a.length ys))

theorem cost (hm : m ≤ 320*1024+96) (hq : q ≤ 2^64) (hw : w ≤ 8) (i : Fin (d+2)) :
    (univ.filter (p.risk a ys i)).card ≤ 2^102 := by
  have h := Nat.mul_le_mul hq hw
  refine (p.count _ _ i).trans ?_
  unfold degree
  split_ifs <;> omega

def test (hm : m ≤ 320*1024+96) (hq : q ≤ 2^64) (hw : w ≤ 8) (i : Fin (d+2)) :
    HayateChecks.Test :=
  .field _ ((p.cost a ys hm hq hw i).trans (by decide))

def verified (log : Log) :=
  (∀ i, log (p.raw i) (draw (p.risk a ys i))) ∧ p.finalState.check

theorem recover {log : Log} (safe : Safe log) (pass : p.verified a ys log)
    {u : Tuple r} (hu : u ∈ a.list ys) (ok : p.openedAt u) : p.valid u := by
  intro i j
  by_contra ne
  let v := rows (d := d) u
  have startBad : active 0 (start (p.packet v)) := by
    rw [active, ite_eq_left rfl]
    exact ⟨i,j,sub_ne_zero.mpr ne⟩
  obtain ⟨l,hit⟩ := (verifier mark).first_loss active mark (fun _ x => x) loss step_loss
    p.answers (start (p.packet v)) startBad (p.finish_at u pass.2 ok) (fun _ => rfl)
  exact safe.scalar (pass.1 l) ⟨u,hu,hit⟩

end Trace

end
end FormalProof4FHE.HasteBoots.HayateSparse
