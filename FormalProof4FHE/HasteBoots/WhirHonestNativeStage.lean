module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeJob
public import FormalProof4FHE.HasteBoots.WhirHonestNativeSeed

@[expose] public section
/-! Initialize both stage messages from registered rows before running the transcript sampler. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeStage
open WhirHonestNativeLookup (Tables brSizes ksSizes br ks)
open WhirHonestNativeAllocation (equations gates)
open WhirHonestNativeJob (plan job space)
open WhirHonestStageSampler (Plan message)
open WhirHonestRegisteredPlan (Member)
open WhirHonestEncodedReader (Bank spec)
open WhirLookupRegistration (Setup)
open WhirGkrTerminal (Data)
open WhirGkrLayout (Chain)
open WhirStageReader (Spec Branch Package)
open WhirStageWire (Registration)
open WhirStageExecution (Trace)
open WhirOtp (Memory)
noncomputable section

def empty (r : ℕ) : Trace r := ⟨([],0),([],0),⟨[],0⟩,([],0),([],0)⟩

structure Stage {s : Setup} (c : Chain s equations gates) (d : Data s) (r : ℕ) where
  cfg : Spec d.shape.extra r
  routes : WhirHonestDestinations.check cfg.book = true
  reg : Registration c d (cfg.book.parts cfg.j)
  source : Plan cfg
  tails : WhirJointList.Bundle r
  bounded : WhirHonestCodeword.Bounded tails
  member : Member (⟨reg,message cfg 0 source (empty r)⟩ : Branch c d cfg) source.src.v

variable {s : Setup} {c : Chain s equations gates} {d : Data s} {r : ℕ} (u : Stage c d r)

def bank : Bank r := fun _ => ⟨u.source.src.v,u.tails,u.bounded⟩

def input : Plan (spec u.cfg (bank u)) :=
  ⟨u.source.src,u.source.head,u.source.middle,u.source.suffix,u.source.size,u.source.width⟩

def branch : Branch c d (spec u.cfg (bank u)) :=
  ⟨u.reg,message _ 0 (input u) (empty r)⟩

theorem active : Member (branch u) ((bank u) (input u).head).rows := u.member

variable {b : Tables brSizes} {z : Tables ksSizes} (x : Data (br b)) (y : Data (ks z))
  (l : Stage (plan x y).left x 186) (h : Stage (plan x y).right y 25)

def init : Package (spec l.cfg (bank l)) (spec h.cfg (bank h)) (br b) (ks z) equations gates 11 :=
  ⟨job x y,space x y,rfl,rfl,branch l,branch h⟩

def seed (t1 t2 : Memory) :
    WhirHonestEncodedRecipe.Design (spec l.cfg (bank l)) (spec h.cfg (bank h))
      (br b) (ks z) equations gates 11 (bank l) (bank h) :=
  ⟨init x y l h,input l,input h,t1,t2,active l,active h,
    WhirHonestPackageWriter.canonical ..⟩

theorem checked : WhirHonestCheckedRoutes.pair l.cfg h.cfg = true :=
  Bool.and_eq_true_iff.mpr ⟨l.routes,h.routes⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestNativeStage
