module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeMaskArithmetic

@[expose] public section
/-! Installing both mask inputs preserves the PBS stage after the recorded reader update. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeMaskReplay
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirHonestNativeMaskStage (Init)
open WhirHonestNativeMaskTape (install)
open WhirHonestWorldReader (reader)
open WhirHonestReaderBranch (stage member)
open WhirHonestReaderFixed (pkg)
open WhirHonestStageRegistry (entry Ready)
open WhirStageReader (Spec make)
open WhirLookupRegistration (Setup)
open WhirHonestPackageSampler (Recipe generate)
open WhirOtp (Memory)
open WhirPbsPlacement (package Fits)
open WhirPbsRelation (Claim)
open WhirPbsCompiler (Layout)
noncomputable section

variable (pr : Digest) (fuel : ℕ) (a : Memory) (w : World)
    {br ks : Setup} {n m k pl pk rl rr : ℕ} {l : Spec pl rl} {z : Spec pk rr}
    (u : Recipe l z br ks n m k)

def replay (t : World) : Recipe (reader l pr fuel t) (reader z pr fuel t) br ks n m k where
  base := pkg pr fuel t u.base
  br := stage pr fuel t l _ u.br
  ks := stage pr fuel t z _ u.ks
  leftTail := u.leftTail
  rightTail := u.rightTail
  leftMember := member _ _ _ _ _ _ _ u.leftMember
  rightMember := member _ _ _ _ _ _ _ u.rightMember
  flags := u.flags

def record := WhirPreludeCases.tape (WhirPreludeTrace.events w (generate pr fuel a u))

theorem ready (t : World) (h : Ready pr fuel a w u) : Ready pr fuel a w (replay pr fuel u t) :=
  ⟨fun e => h.1 ((WhirHonestReaderBranch.failure pr fuel t l _ u.br a w).mp e),
   fun e => h.2 ((WhirHonestReaderBranch.failure pr fuel t z _ u.ks a w).mp e)⟩

variable (x : Claim) (layout : Layout m x.n) (room : Fits u.base x layout)
include room in
def placed := make (package (entry pr fuel a w
  (replay pr fuel u (record pr fuel a w u))) x layout room)

end
noncomputable section
variable (pr : Digest) (fuel : ℕ) (a : Memory) (w : World)
    {br ks : Setup} {n m k pl pk : ℕ} {l : Spec pl 186} {z : Spec pk 25}
    (u : Recipe l z br ks n m k)
    (x : Claim) (layout : Layout m x.n) (room : Fits u.base x layout) (f g : Init)

theorem same (hit : Ready pr fuel a w u) :
    placed pr fuel a w (install f g u) x layout room = placed pr fuel a w u x layout room := by
  have eq : record pr fuel a w (install f g u) = record pr fuel a w u :=
    congrArg WhirPreludeCases.tape (WhirHonestNativeMaskTape.same pr fuel a w f g u hit).1
  unfold placed
  rw [eq]
  have comp := WhirHonestNativeMaskWritten.compiled a f g
    (replay pr fuel u (record pr fuel a w u)) pr fuel w (ready pr fuel a w u _ hit)
    x layout room room
  rcases u with ⟨⟨job,space,hl,hr,bl,dr⟩,rest⟩
  subst pl pk
  exact comp
end
end FormalProof4FHE.HasteBoots.WhirHonestNativeMaskReplay
