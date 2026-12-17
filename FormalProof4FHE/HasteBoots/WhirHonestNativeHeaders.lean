module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeAnchor
public import FormalProof4FHE.HasteBoots.WhirHonestNativeConfig

@[expose] public section
/-! Install both GKR anchors after branch production. The branch program
is unchanged, including its retry guard and all oracle queries. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeHeaders
open InputIndexedOracle NativeTranscript
open WhirHonestNativeStage (Stage seed)
open WhirHonestNativeAnchor (heads attach)
open WhirHonestNativeLookup (Tables brSizes ksSizes br ks)
open WhirHonestNativeAllocation (equations gates)
open WhirHonestNativeJob (plan)
open WhirHonestNativeConfig (Context build)
open WhirHonestCommitPlan (context)
open WhirHonestGuardedProducer (checked)
open WhirHonestPackageSampler (left right)
open WhirHonestEncodedRecipe (recipe)
open WhirHonestCompleteAnchor (Includes)
open WhirHonestChainWriter (write)
open WhirHonestFourRoots (Roots)
open WhirHonestLoop (Run)
open WhirDeltaExecution (Built)
open WhirLookupRegistration (Branch)
open WhirGkrLayout (Chain)
open WhirGkrTerminal (Data)
open WhirOtp (Memory)
noncomputable section

variable (c : Context) {b : Tables brSizes} {z : Tables ksSizes}
    (x : Data (br b)) (y : Data (ks z))
    (l : Stage (plan x y).left x 186) (r : Stage (plan x y).right y 25)
    (a first second : Memory) (roots : Roots)
    (u : Chain (br b) equations gates) (v : Chain (ks z) equations gates)
    (log : List Observation)
local notation "old" => recipe (seed x y l r first second)
abbrev captured := heads c.profile 9 1 a old c.fields roots u v log
local notation "hs" => captured c x y l r a first second roots u v log

def install := build c x y (attach l (hs).1) (attach r (hs).2) a first second

def updated (bs : Input × Input) :=
  recipe (seed x y (attach l bs.1) (attach r bs.2) first second)

local notation "fresh" => updated x y l r first second

theorem kept (bs : Input × Input) :
    left (fresh bs) = left old ∧ right (fresh bs) = right old ∧
    (fresh bs).flags = (old).flags ∧ (fresh bs).br.head = bs.1 ∧ (fresh bs).ks.head = bs.2 :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem unchanged (bs : Input × Input) (i : Chain (br b) equations gates)
    (j : Chain (ks z) equations gates) :
    checked c.profile 9 1 a (fresh bs) c.fields roots i j =
      checked c.profile 9 1 a old c.fields roots i j := by
  have h := kept x y l r first second bs
  unfold checked WhirHonestProducerPair.generate WhirHonestProducerPair.br
    WhirHonestProducerPair.ks WhirHonestGuardedProducer.keep WhirHonestDenominatorPair.GoodPair
  simp only [h.1,h.2.1,h.2.2.1]
  rfl

theorem included (i : Chain (br b) equations gates) (j : Chain (ks z) equations gates)
    (w : World) (o0 o1 : Built)
    (run : Run w (checked c.profile 9 1 a old c.fields roots i j) ((u,o0),(v,o1)) log)
    (p : Branch (br b)) (q : Branch (ks z))
    (hp : p.parent = context c.fields roots c.fields.br (roots 1))
    (hq : q.parent = context c.fields roots c.fields.ks (roots 2)) :
    Includes c.profile 9 1 w p (write u a (left (fresh hs)) (fresh hs).flags.left) (fresh hs).br.head ∧
    Includes c.profile 9 1 w q (write v a (right (fresh hs)) (fresh hs).flags.right) (fresh hs).ks.head := by
  have h := kept x y l r first second hs
  rw [h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2]
  have raw := ((WhirHonestGuardedProducer.exact_run c.profile 9 1 a old c.fields roots i j ((u,o0),(v,o1))).mp run).1
  exact WhirHonestNativeAnchor.both c.profile 9 1 w i a old c.fields roots j u v raw p q hp hq

open WhirLookupRegistration (monitor monitored)
open WhirSharedMachine (shared)

def prepare :=
  monitor (checked c.profile 9 1 a old c.fields roots (plan x y).left (plan x y).right)
    fun obs out => out.map fun pair =>
      install c x y l r a first second roots pair.1.1 pair.2.1 obs

theorem emitted (w : World) (o0 o1 : Built)
    (run : Run w (checked c.profile 9 1 a old c.fields roots (plan x y).left (plan x y).right)
      ((u,o0),(v,o1)) log) :
    Run w (prepare c x y l r a first second roots)
      (install c x y l r a first second roots u v log) log := by
  unfold Run at *
  rw [prepare,monitored,run]
  rfl

theorem history (w : World) :
    (OracleProgram.run (prepare c x y l r a first second roots) (shared w)).run.2 =
    (OracleProgram.run (checked c.profile 9 1 a old c.fields roots
      (plan x y).left (plan x y).right) (shared w)).run.2 := by
  rw [prepare,monitored]

end
end FormalProof4FHE.HasteBoots.WhirHonestNativeHeaders
