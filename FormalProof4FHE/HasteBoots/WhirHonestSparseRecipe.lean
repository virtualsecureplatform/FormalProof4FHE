module
public import FormalProof4FHE.HasteBoots.WhirHonestSparsePadding

@[expose] public section
/-! Clean the two lookup sources before producing any proof messages.
This preserves the compiled multiplicity memories for a fixed registry. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestSparseRecipe
open InputIndexedOracle
open NativeRootMessage (Digest)
open WhirLookupRegistration (Setup)
open WhirStageReader (Spec)
open WhirHonestSparseSource (clean rows)
open WhirHonestSparsePadding (Separate Constants histogram padded)
open WhirHonestPointers (Plan)
open WhirHonestPackageSampler (Recipe left right)
open WhirHonestEncodedReader (Bank)
open WhirHonestEncodedRecipe (Design recipe)
open WhirHonestRetries (ValidPadding)
open WhirHonestGuardedProducer (checked unchanged)
open WhirHonestProducerPair (generate output)
open WhirHonestCommitPlan (Fields)
open WhirHonestLoop (Run)
open WhirOtp (Memory)
open WhirGkrLayout (Chain)
open WhirFixedAssignment (Fixed)
open WhirHonestPackageRun (InputPlan)
open WhirHonestCompiledFields (br ks)
open WhirHonestCompiledWriter (commitments)
noncomputable section

variable {s t : Setup} {n m k pl pk rl rr : ℕ} {l : Spec pl rl} {z : Spec pk rr}
    (x : Recipe l z s t n m k)

def clear : Recipe l z s t n m k :=
  {x with
    br := {x.br with src := {x.br.src with v := rows (left x)}}
    ks := {x.ks with src := {x.ks.src with v := rows (right x)}}
    leftMember := (clean (left x)).member
    rightMember := (clean (right x)).member}

def bank {r : ℕ} (p : Plan s r) (b : Bank r) : Bank r :=
  fun head => {b head with rows := rows p}

def design (b : Bank rl) (d : Bank rr) :
    Design l z s t n m k (bank (left x) b) (bank (right x) d) :=
  ⟨x.base,x.br,x.ks,x.leftTail,x.rightTail,(clean (left x)).member,
    (clean (right x)).member,x.flags⟩

theorem selected (b : Bank rl) (d : Bank rr) : recipe (design x b d) = clear x := rfl

structure Layout : Prop where
  brSeparate : Separate (left x)
  ksSeparate : Separate (right x)
  brConstants : Constants (left x)
  ksConstants : Constants (right x)

theorem valid (ok : Layout x) :
    ValidPadding (left (clear x)) ∧ ValidPadding (right (clear x)) :=
  ⟨padded (left x) ok.brSeparate ok.brConstants,padded (right x) ok.ksSeparate ok.ksConstants⟩

theorem no_rejection (ok : Layout x) {i : ℕ} (pr : Digest) (fuel attempts : ℕ)
    (a : Memory) (h : Fields i k) (v : Fin 4 → Digest) (b : Chain s n m) (d : Chain t n m)
    {w : World} {obs} {lx ly} :
    Run w (checked pr fuel attempts a (clear x) h v b d) (output (clear x) lx ly) obs ↔
      Run w (generate pr fuel attempts a (clear x) h v b d) (output (clear x) lx ly) obs :=
  unchanged _ _ _ _ _ _ _ _ _ (valid x ok).1 (valid x ok).2

variable (u : Fixed) (y : InputPlan u)

theorem memories :
    br u (left (clear y)) = br u (left y) ∧ ks u (right (clear y)) = ks u (right y) :=
  ⟨congrArg (WhirHonestRegistered.br u) (histogram (left y) u.aux),
    congrArg (WhirHonestRegistered.ks u) (histogram (right y) u.aux)⟩

theorem roots {S R : Type} {q g : ℕ} (w : World) (aux : WhirOodBinding.Auxiliary S R q g)
    (layout : WhirHonestLayout.Layout) :
    commitments u (clear y) w aux layout = commitments u y w aux layout := by
  exact congrArg₂ (WhirHonestPathHeader.roots aux layout w (WhirFixedAssignment.compiled u) u.aux)
    (memories u y).1 (memories u y).2

end
end FormalProof4FHE.HasteBoots.WhirHonestSparseRecipe
