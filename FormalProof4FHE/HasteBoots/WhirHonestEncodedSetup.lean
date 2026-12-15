module
public import FormalProof4FHE.HasteBoots.WhirHonestEncodedRecipe

@[expose] public section
/-! Install both encoded readers and their source-selecting recipes.
Only the selected digest needs a successful stage run. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestEncodedSetup
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirLogSelection (Case)
open WhirAuxFork (Parent)
open WhirRootRegistration (root)
open WhirHonestWorldReader (reader)
open WhirHonestEncodedReader (Bank spec uses retained)
open WhirHonestEncodedRecipe (Design recipe compatible)
open WhirHonestReaderSetup (Instance fixed run_iff)
open WhirHonestStageRegistry (entry registry Ready)
open WhirHonestPackageSampler (left right)
open WhirHonestCompiledFields (Checks)
open WhirHonestRetries (ValidPadding)
open WhirPbsRelation (Claim)
open WhirPbsHonest (Wiring honest)
open WhirPbsPlacement (Fits Available)
open WhirPbsCompiler (compile)
open WhirOtp (Memory)
noncomputable section

abbrev InputDesign (c : Case) (w : World) (b : Bank c.rl) (d : Bank c.rr) :=
  Design (reader (spec c.l b) c.d c.fuel w) (reader (spec c.z d) c.d c.fuel w)
    c.br c.ks c.n c.m c.k b d

structure Inputs (w : World) where
  c : Case
  claim : Claim
  aux : Memory
  wiring : Digest → Wiring c.m claim.n
  br : Bank c.rl
  ks : Bank c.rr
  designs : Digest → InputDesign c w br ks
  room : ∀ d, Fits (entry c.d c.fuel aux w (recipe (designs d))) claim (honest claim aux (wiring d))
  free : ∀ d, Available (entry c.d c.fuel aux w (recipe (designs d))).job
    (compile claim (honest claim aux (wiring d)))

variable {w : World} (u : Inputs w)

def setup : Case :=
  {u.c with
    l := reader (spec u.c.l u.br) u.c.d u.c.fuel w
    z := reader (spec u.c.z u.ks) u.c.d u.c.fuel w
    reg := registry u.c.d u.c.fuel u.aux w (fun d => recipe (u.designs d))}

def build : Instance w :=
  ⟨setup u,u.claim,u.aux,u.wiring,fun d => recipe (u.designs d),u.room,u.free⟩

theorem same_layout :
    WhirHonestCheckedRoutes.test (build u).c = WhirHonestCheckedRoutes.test u.c := rfl

theorem derive (i : Instance w) (x : WhirHonestReaderSetup.Plan i.c w) (p : Parent)
    (b : Bank i.c.rl) (d : Bank i.c.rr)
    (lb : WhirHonestEncodedReader.Uses i.c.l b) (rd : WhirHonestEncodedReader.Uses i.c.z d)
    (bs : (b x.br.head).rows = x.br.src.v) (ds : (d x.ks.head).rows = x.ks.src.v)
    (matchRoot : i.recipes (root p) = x) (ready : Ready i.c.d i.c.fuel i.aux w x)
    (bl : ValidPadding (left x)) (dr : ValidPadding (right x)) :
    Checks (fixed i) (left x) (right x) p := by
  obtain ⟨_,run⟩ := (run_iff i x p matchRoot).mpr ready
  obtain ⟨br,ks⟩ := WhirHonestEncodedPackage.compatible i.c.d i.c.fuel i.aux x b d
    (retained _ _ _ _ w lb) (retained _ _ _ _ w rd) bs ds run
  exact ⟨br,ks,WhirHonestPadding.automatic _ _ bl,WhirHonestPadding.automatic _ _ dr⟩

variable (x : WhirHonestReaderSetup.Plan (build u).c w) (p : Parent)

theorem checks (matchRoot : (build u).recipes (root p) = x)
    (ready : Ready u.c.d u.c.fuel u.aux w x)
    (bl : ValidPadding (left x)) (dr : ValidPadding (right x)) :
    Checks (fixed (build u)) (left x) (right x) p :=
  derive (build u) x p u.br u.ks
    (retained _ _ _ _ w (uses u.c.l u.br)) (retained _ _ _ _ w (uses u.c.z u.ks))
    (by rw [← matchRoot]; rfl) (by rw [← matchRoot]; rfl) matchRoot ready bl dr

end
end FormalProof4FHE.HasteBoots.WhirHonestEncodedSetup
