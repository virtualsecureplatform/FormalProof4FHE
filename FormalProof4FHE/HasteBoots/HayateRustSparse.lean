module
public import FormalProof4FHE.HasteBoots.HayateRustProof
public import FormalProof4FHE.HasteBoots.HayateRustBatch

@[expose] public section
/-!
# Reassembling an authenticated stage

Each front part of the tape contains the two mixing coins and the point
returned by the sparse sumcheck. The opening starts exactly at its end.
-/
namespace FormalProof4FHE.HasteBoots.HayateRustSparse

open HayateProfiles (Tape)
open HayateGoldSix (K)
open HayateSumcheck (Bytes)
open HayateStage (Stage)
open HayateVerification (Check)
open HayateOpening (weights)
open HayateRustAccess (read_raw rest)
open HayateRustProof (Switch)
open HayateAuthenticated (Main Key)
open HayateStagePrefix (Size)
open HayateQuantumFold (scalar)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open WhirMultiProof (Cache)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 26000

variable {prof : Protocol16BlowupProfile} {r g d : Nat} {bs : List Bool}
    {cache : Cache} {l : List Tape} {pt : List K} {size : Size} {coins : Bytes (d+2)}

def packed (x y : Tape) (u : Bytes d) : Bytes (d+2) := Fin.cons x (Fin.cons y u)

theorem first (x y : Tape) (u : Bytes d) :
    packed x y u ⟨0,by omega⟩ = x ∧ packed x y u ⟨1,by omega⟩ = y ∧
      ∀ j : Fin d, packed x y u ⟨j.val+2,by omega⟩ = u j := by
  refine ⟨rfl,rfl,?_⟩
  intro j
  change packed x y u j.succ.succ = _
  simp [packed]

theorem join (x y : Tape) (u : Bytes d) :
    List.ofFn (packed x y u) = x :: y :: List.ofFn u := by
  simp [packed,List.ofFn_succ]

def Checked (b : size.Sparse d r) (xs : Bytes (d+2)) (pt : List K) :=
  (b.trace xs).finalState.check ∧ (b.trace xs).finalState.xs = pt

theorem verified (s : Stage d r bs) {loss : Cache → Prop}
    (verify : ∀ w values, Check (s.opening.program w values) loss)
    (checked : Checked (size := ⟨s.stages,s.terms,s.queries,s.width⟩) s.batch coins pt)
    (opened : (verify (weights pt) s.batch.opened).verify cache l) :
    (Check.stage s verify).verify cache (List.ofFn coins ++ l) := by
  have bill : (HayateBatchScript.bill d).length = d+2 := by simp [HayateBatchScript.bill]
  let run := (s.batch.program s.code s.ys).run (List.ofFn coins ++ l)
  change run.finalState.check ∧ (verify (weights run.finalState.xs) run.opened).verify cache
    ((List.ofFn coins ++ l).drop (HayateBatchScript.bill d).length)
  have eq : run = s.batch.trace coins := by unfold run; rw [HayateDraws.batch,read_raw]
  rw [eq,bill,rest,checked.2]
  exact ⟨checked.1,opened⟩

theorem rotation (m : Main prof r) {xs : Bytes (18+2)}
    (checked : Checked (size := m.size) m.batch xs pt)
    (opened : (m.opening (weights pt) m.batch.opened).verify cache l) :
    m.check.verify cache (List.ofFn xs ++ l) :=
  verified m.stage m.opening checked opened

theorem switching (v : Switch prof (26*g+13)) (small : g ≤ 1024) {xs : Bytes (11+2)}
    {b : size.Sparse 11 (26*g+13)}
    (checked : Checked b xs pt)
    (opened : v.Valid (weights pt) b.opened cache l) :
    (v.packet b).check small |>.verify cache (List.ofFn xs ++ l) :=
  verified ((v.packet b).stage small) ((v.packet b).opening small) checked (opened.verify small b)

end
end FormalProof4FHE.HasteBoots.HayateRustSparse
