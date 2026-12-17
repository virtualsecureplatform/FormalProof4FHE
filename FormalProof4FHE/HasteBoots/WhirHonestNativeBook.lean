module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeConfig

@[expose] public section
/-! A single direct query reads the entire four-lane stage with one distinct destination per physical row. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeBook
open WhirStageWire (Shape Book Part Present Batch)
open WhirStageRows (Query)
open WhirStageReader (Spec)
open WhirHonestDestinations (check checked)
open WhirHonestPayload (Source)
open WhirJointSource (Values)
open WhirHonestStageSampler (Plan)
open WhirStageWeights (usable)
noncomputable section

structure Allocation (r : ℕ) where
  off : ℕ
  size : r * 4 < 2^64
  fits : off + r*4 + 4 ≤ usable

variable {r : ℕ} (a : Allocation r)

def shape : Shape := ⟨1,fun _ => 1,fun _ => 1,fun _ _ => ⟨r*4,a.size⟩,0,fun _ => 0⟩

def dest (j : Fin (shape a).stages.val) (i : Fin r) : Present (shape a) 0 j :=
  ⟨⟨0,Nat.zero_lt_one⟩,i.val,Nat.mul_le_mul_right 4 i.isLt,fun _ => a.off⟩

variable (q : Query 0)
def book : Book (shape a) 0 r 0 :=
  ⟨rfl,fun j => ⟨3,rfl,fun _ => q,fun i => .inl (dest a (finCongr (show 0+1 = (shape a).stages.val from rfl) j) i),id⟩⟩

theorem distinct : check (book a q) = true := by
  apply (checked _).mpr
  intro j i k h eq
  exact ⟨by omega,Fin.ext (congrArg (fun p : ℕ × ℕ × ℕ => p.2.2) eq)⟩

def cfg : Spec 0 r where
  shape := shape a
  t := 0
  book := book a q
  j := 0
  plain := rfl
  alloc := fun _ _ _ => (Nat.le_add_right ..).trans a.fits
  off := a.off + r*4
  cap := a.fits
  headBytes := 0
  middleBytes := 0
  gamma := fun _ => 0
  base := fun _ => ⟨0,0,0,0,0,⟨0,fun _ _ => ⟨0,[]⟩⟩,0,0⟩

def source (v : Values r) : Source (book a q) :=
  ⟨v,fun _ => .direct,fun _ => rfl,fun _ => false,fun _ _ => false,0,0⟩

def input (v : Values r) : Plan (cfg a q) :=
  ⟨source a q v,[],fun _ _ => [],fun _ _ _ _ => [],rfl,fun _ _ => rfl⟩

def left : Allocation 186 := ⟨29000,by decide,by decide⟩
def right : Allocation 25 := ⟨30000,by decide,by decide⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestNativeBook
