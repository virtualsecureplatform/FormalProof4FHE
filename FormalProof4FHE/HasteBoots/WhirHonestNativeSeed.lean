module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeLookup
public import FormalProof4FHE.HasteBoots.WhirHonestNativeDirect

@[expose] public section
/-! Create the single-seed standalone request from two encoded row banks and a stage design. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeSeed
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirHonestNativeLookup (Tables brSizes ksSizes br ks)
open WhirHonestNativePublic (Trusted)
open WhirHonestNativeGates (publicDigits native extra)
open WhirHonestNativeDirect (request)
open WhirHonestEncodedReader (Bank)
open WhirHonestQueryInputs (Seed fixed plans)
open WhirHonestGateTable (Table fixedWires)
open WhirHonestStreamDesign (Request)
open WhirHonestCompleteIssue (Static)
open WhirHonestCompleteCollect (base)
open WhirHonestNativeBounds (Shape small)
open WhirHonestPackageRun (InputPlan)
open WhirHonestLayout (standalone)
open WhirHonestCommitPlan (Fields)
open WhirPbsRows (Ciphertext)
open WhirLogSelection (Case)
open WhirOtp (Memory)
noncomputable section

structure Recipe where
  c : Case
  b : Tables brSizes
  d : Tables ksSizes
  left : c.br = br b
  right : c.ks = ks d
  dim : c.k = 11
  budget : c.n = 2^22
  gates : c.m + 1 = 1745
  fuel : c.fuel = 9
  attempts : c.attempts = 1
  rl : c.rl = 186
  rr : c.rr = 25
  gl : c.gl = 41
  gr : c.gr = 25
  aux : Memory
  first : Bank c.rl
  second : Bank c.rr
  seed : Seed c first second
  fields : Fields c.index c.k
  route : WhirHonestCheckedRoutes.test c = true
  blank : ∀ i, seed.base.job.layout.plan.template.equations i =
    (WhirAuxBuilder.constant (m := c.m) 0).row
  last : (WhirStageAllocation.rightSlot seed.base.job seed.base.space).val < 2^20

variable (t : Trusted) (x y : Ciphertext 728) (v : Recipe)

def table : Table Unit := ⟨v.c,request t x y v.c v.aux,v.aux,v.first,v.second,fun _ => v.seed⟩
def route (_ : Digest) := ()
def wires (_ : Unit) := publicDigits v.c.m 1024

def setup : Request :=
  ⟨fixedWires (table t x y v) route (wires v),
    ⟨_,_,_,_,WhirHonestCompleteResponse.config v.c (WhirHonestCompleteResponse.rows v.c)⟩,standalone,fun _ => v.fields,false⟩

local notation "R" => setup t x y v
local notation "T" => table t x y v

private theorem admitTable (q : Table Unit) (f : Unit → WhirPbsHonest.Wiring q.c.m q.claim.n)
    (h : ∀ j, let pkg := (q.seed j).base
      WhirPbsPlacement.gateEnd pkg.job + WhirHonestGateLayout.gates q.claim (f j) ≤ q.c.m+1 ∧
      (WhirStageAllocation.rightSlot pkg.job pkg.space).val + 1 +
        WhirHonestGateLayout.rows q.claim (f j) ≤ q.c.n) :
    (fixedWires q route f).ready = true := by
  unfold fixedWires WhirHonestGateTable.staticTest
  apply decide_eq_true
  exact fun j => decide_eq_true (h j)

theorem ready : (R).table.ready = true := by
  refine admitTable T (wires v) ?_
  intro j
  let z := request t x y v.c v.aux
  change WhirPbsPlacement.gateEnd v.seed.base.job +
      WhirHonestGateLayout.gates z (publicDigits v.c.m z.n) ≤ v.c.m+1 ∧
    (WhirStageAllocation.rightSlot v.seed.base.job v.seed.base.space).val + 1 +
      WhirHonestGateLayout.rows z (publicDigits v.c.m z.n) ≤ v.c.n
  rw [(WhirHonestNativeGates.size _ _).1,native _ _ rfl rfl,Nat.add_zero]
  exact ⟨v.seed.base.job.layout.plan.right.gates,
    (Nat.add_le_add_right v.last extra).trans ((by decide : 2^20 + extra ≤ 2^22).trans v.budget.ge)⟩

local notation "I" => base R (ready t x y v)

def item (_ : Unit) : InputPlan (fixed I) := WhirHonestEncodedRecipe.recipe v.seed

theorem same : plans I = item t x y v ∘ route := rfl

theorem shape : Shape R (ready t x y v) := by
  refine ⟨rfl,v.attempts,v.fuel,v.dim.le.trans (by decide),?_,
    v.rl.le.trans (by decide),v.rr.le.trans (by decide),?_,?_⟩
  · change v.c.gl + v.c.gr ≤ 2^32
    rw [v.gl,v.gr]
    decide
  · change small v.c.br
    rw [v.left]
    exact ⟨by simp only [br,WhirHonestNativeLookup.keys,List.length_ofFn]; decide,
      show 20 ≤ (39 : ℕ) by decide⟩
  · change small v.c.ks
    rw [v.right]
    exact ⟨by simp only [ks,WhirHonestNativeLookup.keys,List.length_ofFn]; decide,
      show 10 ≤ (39 : ℕ) by decide⟩

theorem settings : Static R (ready t x y v) := by
  refine ⟨WhirHonestRecipeSelection.single,WhirHonestEarlyRoots.single,
    Nat.zero_lt_one.trans_le v.attempts.ge,v.route,?_,rfl⟩
  intro k
  apply WhirHonestStableRows.previous
  exact WhirHonestSeedRows.blank _ _ v.blank

end
end FormalProof4FHE.HasteBoots.WhirHonestNativeSeed
