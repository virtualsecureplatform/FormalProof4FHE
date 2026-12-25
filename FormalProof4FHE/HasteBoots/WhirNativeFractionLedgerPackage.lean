module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionLedger
public import FormalProof4FHE.HasteBoots.WhirHonestNativeMaskArithmetic

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionLedgerPackage

open WhirOtp (Memory eval pad)
open WhirGateLayout (Circuit)
open WhirNativeFractionFreeRows (honestFree)
open WhirNativeFractionFreeTables (Sparse writtenRows packageRows)
open WhirNativeFractionLedger (form column columnEq)
open WhirGkrCircuit (Plan spec)
open WhirMultiplicity (circuit)
open WhirStageReader (Package Spec make)
open WhirPbsCompiler (compile)
open WhirPbsPlacement (package Fits)
open WhirPbsHonest (honest Wiring)
open WhirLookupRegistration (Setup)
open WhirTerminalCircuit (built)
open WhirLiftTerminal (fill)
noncomputable section

variable {pl pr rl rr : ℕ} {l : Spec pl rl} {r : Spec pr rr}
    {br ks : Setup} {n m k : ℕ}

def Represents (c : Circuit n m k) (p : Plan br ks n m k) :=
  ∀ g z, eval g (column p z) = pad g (m*4) + form c g z

theorem compiledPackage (v : Package l r br ks n m k) (claim : WhirPbsRelation.Claim)
    (a : Memory) (w : Wiring m claim.n)
    (room : Fits v claim (honest claim a w)) (empty : (compile claim (honest claim a w)).mul.length = 0)
    (blank : Sparse v.job.layout.plan) :
    Represents (circuit (spec (built (fill (make (package v claim (honest claim a w) room))).layout)))
      v.job.layout.plan := by
  let t := package v claim (honest claim a w) room
  have free : Sparse t.job.layout.plan :=
    writtenRows v.job v.space _ room blank (honestFree claim a w) empty
  exact fun g z => columnEq _ g z (packageRows t free)

theorem claim (c : Circuit n m k) (p : Plan br ks n m k) (rep : Represents c p)
    (a : Memory) (z) :
    let w := WhirGateBalance.balanced c a
    pad w 32276 + eval w (column p z) = WhirGateBalance.y c a z := by
  intro w
  rw [rep,WhirGateBalance.y,WhirAuxLinear.Ledger.gateValue,WhirAuxLinear.Ledger.gateTerms,
    WhirOtp.eval_joined]
  simp only [WhirOtp.eval_scaled]
  rw [← add_assoc]
  rfl

open WhirFixedAssignment (Fixed compiled)
open WhirHonestQuerySchedule (Job fixed plan)
open WhirHonestStageRegistry (entry)
open WhirHonestCompleteInstalled (target selected)
open WhirHonestReaderTape (recorded)
open WhirHonestRegistryReplay (key)
open WhirNativeFractionInstalled (Blank transported)
open WhirRootRegistration (root packets)

variable {S R : Type} {q g : ℕ} (aux : WhirOodBinding.Auxiliary S R q g)
    (layout : WhirHonestLayout.Layout) (u : Fixed) (j : Job u) (w : InputIndexedOracle.World)
    (z : WhirAuxFork.Parent)

local notation "E" => entry u.base.d u.base.fuel u.aux w
local notation "P" => plan u j
local notation "F" => fixed u j
local notation "A" => target aux layout u w j

/-- The selected job transports all gate coefficients, including the
powers in the gaps reserved for stage, terminal and PBS equations. -/
theorem chosen (current : root z = key aux layout u w) (empty : Blank u j.key)
    (blank : Sparse (E P).job.layout.plan) :
    Represents (WhirPbsRelation.circuit (compiled A) z) (E P).job.layout.plan := by
  have eq : (E (selected u w j)).job.layout.plan = (E P).job.layout.plan :=
    transported F w P (recorded F P w)
  have sp : Sparse (E (selected u w j)).job.layout.plan := by rw [eq]; exact blank
  let f := fun d : WhirLiftTerminal.Stage u.base.br u.base.ks u.base.n u.base.m u.base.k =>
    circuit (spec (built (fill d).layout))
  have same : WhirPbsRelation.circuit (compiled A) z =
      f (WhirHonestNativeMaskArithmetic.arithmetic u j w) :=
    congrArg f (WhirHonestNativeMaskArithmetic.atRoot u j w aux layout z current)
  rw [same,← eq]
  exact compiledPackage (E (selected u w j)) u.claim u.aux (u.wiring j.key)
    ((fixed u j).room j.key) empty sp

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionLedgerPackage
