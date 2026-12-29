module
public import FormalProof4FHE.HasteBoots.HayateStatementMatch

@[expose] public section
/-!
# Executable comparison of public ciphertexts in the two frames

The independent argument consists of the caller's original operands
and output. The handoff occurs inside the two frames. The only data
needed from the public key for these comparisons are its commitments.
-/
namespace FormalProof4FHE.HasteBoots.HayateFrameCheck

open HayateLocations (Version)
open HayateParentBytes (Primary Secondary)
open HayateStatementWords (Inputs C Operands Gate sent value allowed Matches handoff)
open HayatePublicClaim (validated repeated)
open HayateSetupBytes (mainContexts keyContexts)
open HayateCircuit (Claim)
set_option maxRecDepth 21000
set_option maxHeartbeats 1400000

abbrev GateIO := Inputs × C

def check : (v : Version) → Gate v → GateIO → Bool
  | .fused, g, o => decide (value g.1.1 = o.1.1 ∧ value g.1.2 = o.1.2 ∧ value g.2 = o.2)
  | .prefixed, g, o => decide (value g.1.1 = NativePublic.add o.1.1 o.1.2 ∧
      (∀ i, WhirMultiProof.baseValue (g.1.2 i) = NativePublic.nandLut 1 i) ∧ value g.2 = o.2)

theorem agrees (v : Version) (g : Gate v) (o : GateIO) :
    check v g o = true ↔ sent v g.1 o.1 ∧ value g.2 = o.2 := by
  cases v <;> simp only [check,decide_eq_true_eq,sent,and_assoc]

theorem permitted (v : Version) (x : Operands v) (y : Inputs) (h : sent v x y) :
    allowed v x := by
  cases v
  · trivial
  exact h.2

variable {v : Version} {k : ℕ} (x : Primary v k) (y : Secondary v k) (t : Fin k → GateIO)

def contexts : Bool :=
  decide (x.2.1 = mainContexts x.1 (x.2.1 5) (x.2.1 16) ∧
    y.1 = x.1.2.2 ∧ y.2.1 = keyContexts x.1.2.2 (x.2.1 16))

def copies : Bool :=
  decide (∀ i, handoff (y.2.2.1 i) = handoff (x.2.2.2.2.2.2 i) ∧
    value (y.2.2.2.1 i,y.2.2.2.2.1 i) = value (x.2.2.1 i).2)

def accept := contexts x y && copies x y && decide (∀ i, check v (x.2.2.1 i) (t i))

theorem compare :
    accept x y t = true ↔ validated x ∧ repeated x y ∧
      ∀ i, sent v (x.2.2.1 i).1 (t i).1 ∧ value (x.2.2.1 i).2 = (t i).2 := by
  simp only [accept,contexts,copies,Bool.and_eq_true,decide_eq_true_eq,agrees]
  constructor
  · rintro ⟨⟨⟨a,b,c⟩,d⟩,h⟩
    exact ⟨⟨a,fun i => permitted v _ _ (h i).1⟩,⟨b,c,d⟩,h⟩
  rintro ⟨⟨a,_⟩,⟨b,c,d⟩,h⟩
  exact ⟨⟨⟨a,b,c⟩,d⟩,h⟩

theorem claim (c : Claim k) (stride : c.statement.stride = 1)
    (a : ∀ i, handoff (x.2.2.2.2.2.2 i) = c.handoff i) :
    accept x y (fun i => (c.statement.inputs i,c.outputs i)) = true ↔
      validated x ∧ repeated x y ∧ Matches v c.statement.key x.2.2.1 x.2.2.2.2.2.2 c := by
  rw [compare]
  simp only [Matches,stride,a,true_and]

end FormalProof4FHE.HasteBoots.HayateFrameCheck
