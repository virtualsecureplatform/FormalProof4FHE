module
public import FormalProof4FHE.HasteBoots.HayateSuffix

@[expose] public section
/-!
# Composing verification on supplied opening blocks

A verification pairs an algebraic script with an acceptance check on
the transmitted blocks and a path check. The loss predicate depends on
the trees. It stays fixed when the verifier processes earlier coins.
-/
namespace FormalProof4FHE.HasteBoots.HayateVerification

open HayateProfiles (Tape)
open HayateScript (Script Runs)
open HayateMultiproof (Opening)
open HayateRepresentable (serial mapped)
open HayateStage (Stage calls)
open HayateOpening (weights)
open HayateChecks (Safe Log)
open WhirMultiProof (Cache)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 18000

structure Check {bs : List Bool} (s : Script Prop bs) (loss : Cache → Prop) where
  verify : Cache → List Tape → Prop
  paths : Cache → List Tape → Prop
  equivalence : ∀ final raw, ¬ loss final → (verify final raw ↔ paths final raw ∧ s.run raw)

namespace Check

variable {bs cs : List Bool} {loss : Cache → Prop} {A : Type} {s : Script Prop bs}

def opening {n : ℕ} {p : HayateWhirScript.Proof n bs}
    (u : Opening p) (c : HayateSumcheck.Claim) : Check (p.program c) (fun final => u.loss final) where
  verify final := u.verify final c
  paths final := u.paths final c
  equivalence final raw := u.equivalence final c raw

def bind (a : Script A bs) {f : A → Script Prop cs} (v : ∀ x, Check (f x) loss) :
    Check (a.bind f) loss where
  verify final l := (v (a.run l)).verify final (l.drop bs.length)
  paths final l := (v (a.run l)).paths final (l.drop bs.length)
  equivalence final raw safe := by
    rw [serial]
    exact (v _).equivalence _ _ safe

def and (p : Prop) (v : Check s loss) : Check (s.map (fun ok => p ∧ ok)) loss where
  verify final raw := p ∧ v.verify final raw
  paths := v.paths
  equivalence final raw safe := by rw [mapped,v.equivalence final raw safe,and_left_comm]

theorem accept (v : Check s loss) {final : Cache} {raw : List Tape} (safe : ¬ loss final)
    (ok : v.verify final raw) : s.run raw :=
  ((v.equivalence final raw safe).mp ok).2

theorem reject (v : Check s loss) {final : Cache} {raw : List Tape} (ok : v.verify final raw)
    (no : ¬ s.run raw) : loss final :=
  by_contra fun safe => no (v.accept safe ok)

variable {d r : ℕ} (p : Stage d r bs)

def stage (v : ∀ w values, Check (p.opening.program w values) loss) :
    Check p.verify loss :=
  bind (p.batch.program p.code p.ys) (f := fun t =>
    (p.opening.program (weights t.finalState.xs) t.opened).map (fun ok => t.finalState.check ∧ ok))
    (fun t => and t.finalState.check (v _ _))

theorem recover (v : Check p.verify loss) {final : Cache} {raw : List Tape}
    (good : ¬ loss final) (ok : v.verify final raw) {log : Log}
    (safe : Safe log) (len : raw.length = (calls d bs).length)
    (seen : ∀ i : Fin raw.length, log raw[i.val] (p.verify.current (raw.take i.val)).bad) :
    p.valid :=
  p.recover safe (Runs.replay p.verify _ len seen) (v.accept good ok)

end Check
end
end FormalProof4FHE.HasteBoots.HayateVerification
