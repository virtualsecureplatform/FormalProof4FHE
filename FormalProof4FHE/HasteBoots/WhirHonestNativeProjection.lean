module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeBook

@[expose] public section
/-! Register a packed projection for every source and route the high variables into physical rows. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeProjection
open WhirHonestNativeBook (Allocation cfg book dest input)
open WhirHonestNativeAllocation (equations gates)
open WhirGkrLayout (Chain)
open WhirLookupRegistration (Setup)
open WhirLookupLayout (Req)
open WhirGkrTerminal (Data start)
open WhirStageRows (Query)
open WhirStageWire (Registration)
open WhirLiftSource (original)
open WhirStageWeights (usable)
open NativeRootMessage (Digest)
open WhirHonestNativeStage (Stage)
open WhirJointSource (Values)
noncomputable section

structure Projection (s : Setup) (r : ℕ) where
  vars : ℕ
  size : vars + 2 = s.layers + 1
  depth : ℕ
  low : depth ≤ vars
  width : depth ≤ 16
  slots : ℕ
  nonempty : 0 < slots
  roots : Fin slots → Digest
  capacity : start s + slots*4 ≤ usable
  col : Req s.keys → Fin slots
  alloc : Allocation r
  fit : slots * 2^(vars-depth) ≤ r

variable {s : Setup} {r : ℕ} (p : Projection s r)

def data : Data s where
  shape := ⟨2,0,p.vars,rfl,p.size⟩
  bank := ⟨p.slots,p.nonempty,p.roots,0,start s,p.capacity⟩
  allocated := rfl
  logical := fun _ => 2^(s.layers+1)
  fits := fun _ => le_rfl
  columns := fun i => .tuple 1 (fun _ => p.col i)

variable (c : Chain s equations gates)

def query : Query 0 :=
  ⟨(original c (data p)).toList.take p.depth,by
    exact (Nat.mul_le_mul_right 4 (Nat.pow_le_pow_right (by decide : 0 < 2)
      ((List.length_take_le _ _).trans p.width))).trans (by decide)⟩

theorem rows : p.slots * 2^((original c (data p)).toList.drop p.depth).length ≤ r := by
  rw [List.length_drop,PackedSumcheckSubclaim.Query.length_toList]
  exact p.fit

def reg : Registration c (data p) ((book p.alloc (query p c)).parts 0) where
  depth := p.depth
  fits := p.low
  width := (query p c).fit
  count := fun _ => r
  layout := fun i u => some ((finProdFinEquiv
    ((show Fin p.slots from i.val),FlatMatrixFold.index _ u)).castLE (rows p c))
  row := fun _ j => j
  query := fun _ => ⟨0,Nat.zero_lt_one⟩
  low := fun _ => rfl
  off := fun _ => p.alloc.off
  cap := fun _ => (Nat.le_add_right ..).trans p.alloc.fits
  ref := fun _ j => dest p.alloc _ j
  route := fun _ _ => rfl
  number := fun _ _ => rfl
  address := fun _ _ => rfl

abbrev branch (v : Values r) : WhirStageReader.Branch c (data p) (cfg p.alloc (query p c)) :=
  ⟨reg p c,WhirHonestStageSampler.message _ 0 (input p.alloc (query p c) v)
    (WhirHonestNativeStage.empty r)⟩

def stage (v : Values r) (h : WhirHonestRegisteredPlan.Member (branch p c v) v) :
    Stage c (data p) r :=
  ⟨cfg p.alloc (query p c),WhirHonestNativeBook.distinct _ _,reg p c,
    input p.alloc (query p c) v,0,fun _ => by simp,h⟩

theorem zero (h : ∀ i, [0] ∈ (s.keys.get i).table) :
    WhirHonestRegisteredPlan.Member (branch p c 0) 0 := by
  intro i u _
  have get (j : WhirJointSource.Pointer r 18) :
      WhirHonestPointers.get 0 j = 0 := by cases j <;> rfl
  change (List.ofFn fun _ : Fin 1 => WhirHonestPointers.get (0 : Values r)
    (WhirHonestRegisteredPlan.layout (branch p c 0) (p.roots (p.col i)) u)) ∈ _
  rw [List.ofFn_succ,List.ofFn_zero,get]
  exact h i

end
end FormalProof4FHE.HasteBoots.WhirHonestNativeProjection
