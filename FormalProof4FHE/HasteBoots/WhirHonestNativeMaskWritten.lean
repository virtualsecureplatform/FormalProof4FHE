module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeMaskRows

@[expose] public section
/-! Compare the arithmetic packages before and after the stage writer fills both lookup banks. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeMaskWritten
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirHonestNativeMaskStage (Init)
open WhirHonestNativePairedWire (replaceRows update)
open WhirHonestNativeMaskTape (install)
open WhirHonestNativeVeilReader (copy setRow)
open WhirStageReader (Spec Package resize)
open WhirLookupRegistration (Setup)
open WhirHonestPackageWriter (build job terminal plan chains Choices)
open WhirHonestPackageSampler (Recipe Pair assemble fill)
open WhirHonestPointers (Plan)
open WhirOtp (Memory)
noncomputable section

variable {br ks : Setup} {n m k pl pk : ℕ} {l : Spec pl 186} {z : Spec pk 25}
    (p : Package l z br ks n m k) (a : Memory) (f g : Init)

set_option maxHeartbeats 800000 in
theorem written (x : Plan br 186) (y : Plan ks 25) (flags : Choices br ks) :
    build a (replaceRows p f g) x y flags = replaceRows (build a p x y flags) f g := by
  rcases br with ⟨_,_,_|_,_⟩ <;> rcases ks with ⟨_,_,_|_,_⟩ <;>
    dsimp only [build,job,terminal,plan,chains,replaceRows,update,WhirHonestRebind.branch,
      WhirHonestRebind.data,WhirHonestRebind.move,WhirHonestBank.branch,WhirHonestBank.install,
      setRow,copy,resize] <;> rfl

variable (u : Recipe l z br ks n m k)

theorem assembled (out : Pair u) :
    assemble a (install f g u) (copy _ f out.1,copy _ g out.2) =
      replaceRows (assemble a u out) f g :=
  written (fill u out) a f g (WhirHonestPackageSampler.left u) (WhirHonestPackageSampler.right u) u.flags

open WhirHonestStageRegistry (Ready entry payloads)
variable (pr : Digest) (fuel : ℕ) (w : World)

theorem registered (hit : Ready pr fuel a w u) :
    entry pr fuel a w (install f g u) = replaceRows (entry pr fuel a w u) f g := by
  obtain ⟨obs,x⟩ := (WhirHonestStageRegistry.exact_entry _ _ _ _ _).mpr hit
  obtain ⟨out,h,_⟩ := (WhirHonestPackageSampler.exact_run _ _ _ _).mp x
  have y := WhirHonestNativeMaskTape.transport pr fuel a w f g u out obs h
  have eq : payloads pr fuel a w u = out := by
    have yes : WhirGroundQueries.answer (WhirHonestStagePair.both pr fuel a u.br u.ks) w =
        some out := congrArg Prod.fst h
    unfold payloads
    rw [yes]
    rfl
  refine (WhirHonestStageRegistry.sampled _ _ _ _ _ y).trans ((assembled a f g u out).trans ?_)
  unfold entry
  rw [eq]

theorem compiled (hit : Ready pr fuel a w u) (claim : WhirPbsRelation.Claim)
    (layout : WhirPbsCompiler.Layout m claim.n)
    (room : WhirPbsPlacement.Fits (entry pr fuel a w u) claim layout)
    (room' : WhirPbsPlacement.Fits (entry pr fuel a w (install f g u)) claim layout) :
    WhirStageReader.make (WhirPbsPlacement.package (entry pr fuel a w (install f g u)) claim layout room') =
    WhirStageReader.make (WhirPbsPlacement.package (entry pr fuel a w u) claim layout room) := by
  revert room'
  rw [registered a f g u pr fuel w hit]
  intro _
  exact WhirHonestNativeMaskRows.placed _ f g claim layout room

open WhirHonestParentReplay (respond)
open WhirHonestNativeMaskRows (rows frozen)
open WhirRootRegistration (packets)
open WhirStageReader (make)
open WhirHonestDecoderCase (specialize)
open WhirPbsPlacement (package Fits)

variable (y : WhirPbsCase.Request) (parent : WhirAuxFork.Parent)
local notation "C" => WhirPbsCase.build y

theorem response (recipe : Recipe l z (C).br (C).ks (C).n (C).m (C).k)
    (hit : Ready pr fuel a w recipe)
    (layout : WhirPbsCompiler.Layout (C).m y.claim.n)
    (room : Fits (entry pr fuel a w recipe) y.claim layout)
    (room' : Fits (entry pr fuel a w (install f g recipe)) y.claim layout)
    (s : WhirAuxFork.Parent → WhirLiftTerminal.Stage (C).br (C).ks (C).n (C).m (C).k)
    (original : make (packets (C).reg parent) =
      make (package (entry pr fuel a w recipe) y.claim layout room))
    (current : s parent =
      make (package (entry pr fuel a w (install f g recipe)) y.claim layout room'))
    (budget : ℕ) (body : WhirForkVerifier.Wire (C).k) :
    let _ := (C).nz
    respond (k := (C).k) (C).pow18 pr (WhirHonestParentRegistry.compiled (specialize y parent)) budget fuel parent body =
      respond (k := (C).k) (C).pow18 pr (rows (C).ctx s) budget fuel parent body := by
  let _ := (C).nz
  have h := compiled a f g recipe pr fuel w hit y.claim layout room room'
  exact WhirHonestParentReplay.same (k := (C).k) _ _ _ _ _ _ _ _
    (frozen y parent s (original.trans (current.trans h).symm))
end
end FormalProof4FHE.HasteBoots.WhirHonestNativeMaskWritten
