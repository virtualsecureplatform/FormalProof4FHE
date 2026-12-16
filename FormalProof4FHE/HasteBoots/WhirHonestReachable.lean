module
public import FormalProof4FHE.HasteBoots.WhirHonestMenuCompletion

@[expose] public section
/-! Index capacity checks by reachable routing decisions, preserving the digest-selected design. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestReachable
open InputIndexedOracle (Byte)
open NativeRootMessage (Digest)
open WhirPbsHonest (Wiring)
open WhirHonestGateTable (Table Checked design reads staticTest)
open WhirHonestGateInputs (check build)
open WhirHonestGateLayout (gates compiled)
open WhirHonestWireShape (Data size)
open WhirHonestQueryInputs (fixed plans)
open WhirPbsPlacement (gateEnd)
noncomputable section

structure Keys (α : Type) where
  read : Digest → α
  covers : Function.Surjective read

/-- Arbitrary digest functions admit an exact reference index. -/
def image {β : Type} (f : Digest → β) : Keys (Set.range f) where
  read r := ⟨f r,r,rfl⟩
  covers := by
    rintro ⟨_,r,rfl⟩
    exact ⟨r,rfl⟩

/-- Enumerate only the bytes consulted by the routing decision. -/
def bytes (s : Finset (Fin 64)) : Keys (s → Byte) where
  read r i := r i
  covers := by
    intro x
    refine ⟨fun i => if h : i ∈ s then x ⟨i,h⟩ else 0,?_⟩
    funext i
    simp [i.property]

theorem count (s : Finset (Fin 64)) : Fintype.card (s → Byte) = 256^s.card := by
  simp [Byte]

variable {ι α : Type} (t : Table ι) (keys : Keys α) (route : α → ι)
    (pattern : α → Wiring t.c.m t.claim.n) (payload : Digest → Data t.c.m t.claim.n)

def table : Table α := ⟨t.c,t.claim,t.aux,t.br,t.ks,t.seed ∘ route⟩

def wires (r : Digest) := WhirHonestWireShape.bind (pattern (keys.read r)) (payload r)

theorem same :
    design (table t route) keys.read (wires t keys pattern payload) =
    design t (route ∘ keys.read) (wires t keys pattern payload) := rfl

variable [Fintype α]

def capacity := staticTest (table t route) pattern

theorem exactCapacity : capacity t route pattern = true ↔
    ∀ r, check (design t (route ∘ keys.read) (wires t keys pattern payload)) r = true := by
  refine (WhirHonestGateTable.exactTest (table t route) keys.read pattern keys.covers).trans ?_
  apply forall_congr'
  intro r
  rw [reads,reads,Function.comp_apply]
  unfold wires
  rw [(size ..).1,(size ..).2]
  rfl

def checked : Checked where
  design := design t (route ∘ keys.read) (wires t keys pattern payload)
  ready := capacity t route pattern
  valid := (exactCapacity t keys route pattern payload).mp

def rows := WhirHonestStableTable.rows (table t route) (fun j => gates t.claim (pattern j))

private theorem interval {n m k : ℕ} (a : WhirOtp.Memory) (c : WhirGateLayout.Circuit n m k)
    (s len : ℕ) :
    WhirHonestStableRows.check a c (s + len) [] = true ↔
      WhirHonestStableRows.check a c s (List.range' s len) = true := by
  refine ⟨WhirHonestStableTable.raised a c s len len le_rfl,?_⟩
  unfold WhirHonestStableRows.check
  intro ok
  apply decide_eq_true
  intro i
  obtain ⟨guard,zero⟩ := of_decide_eq_true ok i
  refine ⟨?_,zero⟩
  intro e he
  obtain ⟨low,out⟩ := guard e he
  rw [List.mem_range'_1] at out
  exact ⟨by omega,List.not_mem_nil⟩

theorem exactRows (ok : ∀ r, check (design t (route ∘ keys.read)
    (wires t keys pattern payload)) r = true) :
    rows t route pattern = true ↔
      let i := build (design t (route ∘ keys.read) (wires t keys pattern payload)) ok
      ∀ r, WhirHonestStableRows.test (fixed i) (plans i r) r = true := by
  unfold rows WhirHonestStableTable.rows
  rw [decide_eq_true_eq,Function.Surjective.forall keys.covers]
  apply forall_congr'
  intro r
  have room := ok r
  rw [check,decide_eq_true_eq] at room
  let job := (t.seed (route (keys.read r))).base.job
  let w := wires t keys pattern payload r
  have span := compiled (gateEnd job) t.claim w t.aux room.1
  change WhirHonestStableRows.check t.aux job.layout.plan.template
    (gateEnd job + gates t.claim (pattern (keys.read r))) [] = true ↔
    WhirHonestStableRows.check t.aux job.layout.plan.template (gateEnd job)
      ((WhirPbsCompiler.compile t.claim (WhirPbsHonest.honest t.claim t.aux
        (WhirHonestGateLayout.wiring (gateEnd job) t.claim w))).mul.map fun p => p.idx.val) = true
  rw [span.indices,← interval]
  unfold w wires
  rw [(size ..).1]

end
end FormalProof4FHE.HasteBoots.WhirHonestReachable
