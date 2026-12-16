module
public import FormalProof4FHE.HasteBoots.WhirHonestGateSupport
public import FormalProof4FHE.HasteBoots.WhirHonestQueryFixed
import all FormalProof4FHE.HasteBoots.WhirHonestQueryFixed

@[expose] public section
/-! Validate seed gates that survive both GKR installation and the PBS patch. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStableRows
open WhirHonestGateSupport (stable)
open WhirOtp (Memory)
open WhirGateLayout (Circuit)
open WhirPbsWord (memory correct)
open WhirPbsPlacement (gateEnd)
open WhirPbsAssignment (Assignment pads block)
open WhirHonestSeparation (template)
open WhirRootRegistration (root packets)
open WhirFixedAssignment (Fixed assignment)
open WhirHonestPackageRun (InputPlan)
open NativeRootMessage (Digest)
open WhirPbsCompiler (compile)
open WhirPbsHonest (honest)
open scoped Classical
noncomputable section

variable {n m k : ℕ} (a : Memory) (t : Circuit n m k) (start : ℕ) (used : List ℕ)

def strict := decide (∀ i,
  (∀ e ∈ (t.equations i).gate, start ≤ e.1 / 4 ∧ e.1 / 4 ∉ used) ∧
  (t.equations i).value a (memory t a) = 0)

def check := decide (∀ i,
  stable (t.equations i).gate start ∧
  (∀ e ∈ (t.equations i).gate, e.1 / 4 ∉ used) ∧
  (t.equations i).value a (memory t a) = 0)

theorem relax (h : strict a t start used = true) : check a t start used = true := by
  apply decide_eq_true
  intro i
  obtain ⟨guard,zero⟩ := of_decide_eq_true h i
  exact ⟨fun e he => .inl (guard e he).1,fun e he => (guard e he).2,zero⟩

/-- Test the PBS interval by its endpoints without allocating the list of slots. -/
def reserved (len : ℕ) := decide (∀ i,
  stable (t.equations i).gate start ∧
  (∀ e ∈ (t.equations i).gate, e.1 / 4 < start ∨ start + len ≤ e.1 / 4) ∧
  (t.equations i).value a (memory t a) = 0)

theorem interval (len : ℕ) :
    reserved a t start len = check a t start (List.range' start len) := by
  simp only [reserved,check,List.mem_range'_1,not_and_or,not_le,not_lt]

theorem shorter {len count : ℕ} (le : len ≤ count) (h : reserved a t start count = true) :
    reserved a t start len = true := by
  apply decide_eq_true
  intro i
  obtain ⟨pre,guard,zero⟩ := of_decide_eq_true h i
  exact ⟨pre,fun e he => (guard e he).imp_right ((Nat.add_le_add_left le _).trans ·),zero⟩

theorem exactCheck : check a t start used = true ↔ ∀ i,
    (∀ e ∈ (t.equations i).gate, e.1 / 4 ∉ used) ∧
    ∀ b : Memory, (∀ j, j < (m+1)*4 → start ≤ j / 4 → memory t a j = b j) →
      (t.equations i).value a b = 0 := by
  rw [check,decide_eq_true_eq]
  apply forall_congr'
  intro i
  rw [WhirHonestGateSupport.exactTest _ _ (t.gate i) (memory t a)]
  constructor
  · rintro ⟨same,free,zero⟩
    refine ⟨free,fun b high => ?_⟩
    unfold WhirAuxLinear.Equation.value at zero ⊢
    rwa [← same b high]
  · rintro ⟨free,all⟩
    have zero := all (memory t a) (fun _ _ _ => rfl)
    refine ⟨?_,free,zero⟩
    intro b high
    exact add_left_cancel (zero.trans (all b high).symm)

theorem linear (rows : ∀ i, (t.equations i).gate = [] ∧
    (t.equations i).constant = -WhirOtp.eval a (t.equations i).aux) :
    check a t start used = true := by
  apply relax
  apply decide_eq_true
  intro i
  rw [WhirAuxLinear.Equation.value,(rows i).1,(rows i).2,neg_add_cancel,zero_add]
  exact ⟨fun _ h => (List.not_mem_nil h).elim,rfl⟩

def indices (b : WhirPbsEmit.Block m) := b.mul.map fun p => p.idx.val

theorem installed (v : Assignment) (p : WhirAuxFork.Parent)
    (ok : check (pads v p) (template v p) (WhirHonestSeparation.bound v p)
      (indices (block v p)) = true) :
    WhirHonestBaseCircuit.Template v p := by
  unfold check at ok
  have h := of_decide_eq_true ok
  constructor
  · rintro i ⟨_,e,mem,g,hg,eq⟩
    exact (h i).2.1 e mem (List.mem_map.mpr ⟨g,hg,eq.symm⟩)
  intro i
  refine Eq.trans ?_ (h i).2.2
  unfold WhirAuxLinear.Equation.value
  congr 1
  apply WhirHonestGateSupport.unchanged _ _ ((template v p).gate i) (h i).1
  intro lane fit high
  refine WhirGateFrame.coordinate (correct (WhirPbsTransfer.original v p) (pads v p))
    (correct (template v p) (pads v p)) lane fit ?_
  intro j hj
  let pkg := packets v.base.reg p
  exact WhirPbsPlacement.mul pkg.job pkg.space (WhirStageReader.check _ pkg.left.payload)
    (WhirStageReader.check _ pkg.right.payload) (WhirStageReader.lift pkg.left)
    (WhirStageReader.lift pkg.right) j (high.trans_eq hj.symm)

variable (u : Fixed) (x : InputPlan u) (r : Digest)

def slots := indices (compile u.claim (honest u.claim u.aux (u.wiring r)))

def test := check u.aux x.base.job.layout.plan.template (gateEnd x.base.job) (slots u r)

theorem previous (rows : WhirHonestSeedRows.test u x = true) : test u x r = true := by
  apply linear
  exact of_decide_eq_true rows

theorem placed (p : WhirAuxFork.Parent) (w : InputIndexedOracle.World)
    (same : packets u.base.reg p = WhirHonestStageRegistry.entry u.base.d u.base.fuel u.aux w x)
    (ok : test u x (root p) = true) :
    WhirHonestBaseCircuit.Template (assignment u) p := by
  apply installed
  change check u.aux (packets u.base.reg p).job.layout.plan.template
    (gateEnd (packets u.base.reg p).job) (slots u (root p)) = true
  rw [same]
  exact ok

open WhirHonestQueryFixed (fixed plan)
open WhirGkrLayout (Chain)

theorem retarget (b : Chain u.base.br u.base.n u.base.m) (d : Chain u.base.ks u.base.n u.base.m)
    (pos : WhirHonestRetarget.Positions x b d) (room : WhirHonestRegistryPlacement.Within u r x.base)
    (s : Digest) :
    test (fixed u r x b d pos room) (plan u r x b d pos room) s = test u x r := by
  unfold test
  change check u.aux x.base.job.layout.plan.template
    (gateEnd (WhirHonestRetarget.recipe x b d pos).base.job) (slots u r) = _
  rw [WhirHonestQueryFixed.gates]

end
end FormalProof4FHE.HasteBoots.WhirHonestStableRows
