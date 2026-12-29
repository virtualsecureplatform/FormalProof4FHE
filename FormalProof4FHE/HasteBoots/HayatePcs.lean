module
public import FormalProof4FHE.HasteBoots.HayateKey
public import FormalProof4FHE.HasteBoots.HayateLifted
public import FormalProof4FHE.HasteBoots.HayateSparse
public import FormalProof4FHE.HasteBoots.HayateCosts

@[expose] public section
/-!
# The two sparse openings on a single quantum oracle

The conclusion is list recovery for the received words. For each
role, one tuple agrees on a common set of positions and satisfies
every original lane claim. The same tuple is used for repeated rows.
The main tuple is unique given the first DEEP reply. This result
needs an authenticated received-word view with the stated local
tests recorded at the appropriate oracle inputs.
-/
namespace FormalProof4FHE.HasteBoots.HayatePcs

open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open HayateGoldSix (K)
open HayateProfiles (Tape)
open HayateEta (beta)
open HayateChecks HayateBundles HayateSparse HayateCosts
open HayateFiatShamir (success)
open HayateOpening (weights)
open Quantum
open scoped Classical ENNReal
noncomputable section

set_option maxHeartbeats 1400000
set_option maxRecDepth 36000

variable (prof : Protocol16BlowupProfile)

abbrev mainSize := 2^(18+beta prof)

def params : HayateFold.Params (18+beta prof) 0 18 (LiftWhirAndGkr.round7AgreementUpper (beta prof)) :=
  ⟨HayateRounds.lookup 18 (beta prof) HayateRounds.table (by cases prof <;> decide +kernel),
    by cases prof <;> decide +kernel,by omega⟩

def mainCode : Code (mainSize prof) 18 := Code.fromParams (params prof)

theorem initial :
    let s := HayateRounds.schedule prof true true
    s.roundVars 0 = 18 ∧ s.roundDomainBits 0 = 18 + beta prof ∧
    WhirClassicalRounds.factor s 0 = 0 ∧
    ∃ i : Fin s.numRounds, i.val = 0 ∧
      (HayateRounds.checked prof true true i ⟨0, Nat.succ_pos _⟩).cert.A =
        (params prof).check.cert.A := by
  cases prof <;> decide +kernel

structure Main (prof : Protocol16BlowupProfile) where
  stages : ℕ
  terms : ℕ
  rows : ℕ
  queries : ℕ
  width : ℕ
  ys : Matrix (mainSize prof) rows
  trace : Trace 18 stages terms rows queries width
  data : HayateLifted.Data rows
  raw : Fin rows → Tape
  g : Tape
  h : Tape

structure Key (prof : Protocol16BlowupProfile) where
  stages : ℕ
  terms : ℕ
  gates : ℕ
  queries : ℕ
  width : ℕ
  small : gates ≤ 1024
  ys : Matrix (HayateKey.size prof) (26*gates+13)
  trace : Trace 11 stages terms (26*gates+13) queries width
  eta : Tape

variable {prof} {log : Log}

theorem join {n d s m r q w : ℕ} (a : Code n d) (ys : Matrix n r)
    (trace : Trace d s m r q w) (b : HayateLifted.Data r) (raw : Fin r → Tape) (g h : Tape)
    (hw : b.w = weights trace.finalState.xs) (hv : b.values = trace.opened)
    (safe : Safe log) (pass : trace.verified a ys log ∧ b.verified a ys log raw g h) :
    ∃! u, u ∈ a.list ys ∧ trace.valid u ∧ b.firstReply u := by
  obtain ⟨u,h,ok,reply,_⟩ := b.recover a ys safe pass.2
  rw [hw,hv] at ok
  exact ⟨u,⟨h,trace.recover a ys safe pass.1 h ok,reply⟩,fun v hv =>
    b.fixed a ys safe pass.2.1 hv.1 h hv.2.2 reply⟩

namespace Main
variable (b : Main prof)

def verified (log : Log) :=
  b.data.w = weights b.trace.finalState.xs ∧ b.data.values = b.trace.opened ∧
  b.trace.verified (mainCode prof) b.ys log ∧
    b.data.verified (mainCode prof) b.ys log b.raw b.g b.h

def witness (u : Tuple b.rows) :=
  u ∈ (mainCode prof).list b.ys ∧ b.trace.valid u ∧ b.data.firstReply u

theorem recover (safe : Safe log) (pass : b.verified log) : ∃! u, b.witness u := by
  exact join (mainCode prof) b.ys b.trace b.data b.raw b.g b.h pass.1 pass.2.1 safe pass.2.2

end Main

namespace Key
variable (b : Key prof)

def verified (log : Log) :=
  b.trace.verified (HayateKey.code prof) b.ys log ∧
    HayateKey.verified prof b.ys (weights b.trace.finalState.xs) b.trace.opened b.small log b.eta

def witness (u : Tuple (26*b.gates+13)) :=
  u ∈ (HayateKey.code prof).list b.ys ∧ b.trace.valid u

theorem recover (safe : Safe log) (pass : b.verified log) : ∃ u, b.witness u := by
  obtain ⟨u,h,ok⟩ := HayateKey.recover prof b.ys (weights b.trace.finalState.xs)
    b.trace.opened b.small safe pass.2
  exact ⟨u,h,b.trace.recover _ _ safe pass.1 h ok⟩

end Key

def failure (log : Log) :=
  (∃ (prof : Protocol16BlowupProfile) (b : Main prof), b.verified log ∧ ¬∃! u, b.witness u) ∨
  (∃ (prof : Protocol16BlowupProfile) (b : Key prof), b.verified log ∧ ¬∃ u, b.witness u)

theorem sound (safe : Safe log) : ¬ failure log := by
  rintro (⟨_,b,h,no⟩ | ⟨_,b,h,no⟩)
  · exact no (b.recover safe h)
  · exact no (b.recover safe h)

/-- One budget covers both roles, including all the row draws. -/
theorem quantum {D X S : Type} [Fintype D] [DecidableEq D]
    {L : LocalSig} {W : QReg → Type} {A : QReg} {u : ℕ}
    (p : Plan D X S W u) (I : L.Interp)
    (adv : QuantumComp L (qromBatchSpec D Tape) W A) (ρ : SubState A)
    {q Q : ℕ} (hq : adv.IsTotalQueryBound q) (hQ : adv.IsPointBound Q)
    (qt : q ≤ 2^64) (qt' : Q ≤ 2^64) (fit : budget p) :
    success I adv ρ (fun f x => failure (p.log f x)) ≤ ENNReal.ofReal (1 / (2:ℝ)^130) :=
  transfer p I adv ρ hq hQ qt qt' fit _ (fun _ _ h safe => sound safe h)

end
end FormalProof4FHE.HasteBoots.HayatePcs
