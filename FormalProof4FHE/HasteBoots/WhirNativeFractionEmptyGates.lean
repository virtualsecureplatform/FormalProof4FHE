module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionRootCost
public import FormalProof4FHE.HasteBoots.WhirHonestNativeGates

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionEmptyGates
open WhirPbsEmit (Block patch)
open WhirPbsPlacement (write gateEnd)
open WhirPbsRelation (Claim)
open WhirOtp (Memory)
open WhirPbsHonest (honest)
open WhirPbsCompiler (compile)
open WhirHonestNativeGates (publicDigits)
open WhirHonestGateLayout (wiring)
open WhirGkrCircuit (Plan spec full allRows design)
open WhirAuxBuilder (patchedGate installed_gate)
open WhirTopCircuit (base)
open WhirMultiplicity (circuit)
open WhirStageAllocation (Space rightSlot)
open WhirTerminalMachine (Job)
open WhirLookupRegistration (Setup)
noncomputable section

variable {br ks : Setup} {n m k : ℕ}

def compiledGates (p : Plan br ks n m k) := (circuit (spec p)).gates

theorem vacant (p : Plan br ks n m k) (i : Fin (m+1))
    (free : ¬ ∃ x, ((full p).mul x).idx = i) :
    compiledGates p i = p.template.gates i := by
  change (patchedGate (full p) (base (design p)) i).row = _
  rw [patchedGate,Function.extend_apply' _ _ _ free]
  rfl

theorem noProducts (j : Job br ks n m k) (s : Space j) (b : Block m)
    (room : (rightSlot j s).val + 1 + b.rows.length ≤ n)
    (empty : b.mul.length = 0) :
    compiledGates (write j s b room).layout.plan = compiledGates j.layout.plan := by
  let p := j.layout.plan
  let q := (write j s b room).layout.plan
  have same : (full q).mul = (full p).mul := rfl
  funext i
  by_cases has : ∃ x, ((full p).mul x).idx = i
  · obtain ⟨x,rfl⟩ := has
    have eq := installed_gate (full q) (base (design q)) (allRows q) x
    rw [same] at eq
    exact eq.trans (installed_gate (full p) (base (design p)) (allRows p) x).symm
  have free : ¬ ∃ x, ((full q).mul x).idx = i := by rwa [same]
  rw [vacant _ _ free,vacant _ _ has]
  let u := patch b (WhirPbsPlacement.pos j s b room)
  have none : ¬ ∃ x, (u.mul x).idx = i := by
    rintro ⟨x,_⟩
    have lt : x.val < b.mul.length := x.isLt
    omega
  change (patchedGate u (base (design p)) i).row = _
  rw [patchedGate,Function.extend_apply' _ _ _ none]
  rfl

def publicLayout (j : Job br ks n m k) (x : Claim) (a : Memory) :=
  honest x a (wiring (gateEnd j) x (publicDigits m x.n))

theorem publicEmpty (j : Job br ks n m k) (x : Claim) (a : Memory) :
    (compile x (publicLayout j x a)).mul.length = 0 := by
  have empty := (WhirHonestNativeGates.size m x).1
  have h := WhirHonestGateLayout.compiled (gateEnd j) x (publicDigits m x.n) a
    (by rw [empty,Nat.add_zero]; exact j.layout.plan.right.gates)
  have eq := congrArg List.length h.indices
  rw [empty,List.length_map,List.length_range'] at eq
  exact eq

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionEmptyGates
