module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionMaskBridge

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionMaskExtra

open WhirStageReader (Spec resize Message)
open WhirHonestStageSampler (Plan)
open WhirHonestStagePair (both)
open WhirHonestNativeMaskStage (Init)
open WhirHonestNativeVeilReader (setRow)
open WhirNativeFractionStageView (program props)
open WhirNativeFractionStageViewPair (sample viewed)
open WhirOtp (Memory)
open InputIndexedOracle (World)
open NativeRootMessage (Digest)
noncomputable section

open WhirHonestNativeStage (Stage input branch)
open WhirHonestNativeAllocation (equations gates)
open WhirHonestNativeMaskStage (put)
open WhirHonestNativeAnchor (attach)
open WhirHonestRequery (stage)
open WhirGkrTerminal (Data)
open WhirGkrLayout (Chain)
open WhirLookupRegistration (Setup)
open InputIndexedOracle (Input)
variable {n p : ℕ} {s : Spec p n} (x : Plan s) (pr : Digest) (a : Memory) (i : Init)

def projected (e : p = 0) : WhirForkExecution.Check (WhirStageExecution.Trace n) := by
  subst p
  exact program pr a x

def changed : Plan (setRow s i) := ⟨x.src,x.head,x.middle,x.suffix,x.size,x.width⟩

theorem unchanged (e : p = 0) :
    projected (changed x i) pr a e = projected x pr a e := by
  subst p
  rfl

variable {reg : Setup} {c : Chain reg equations gates} {d : Data reg}
    (b : Stage c d n) (hd : Input) (fresh : Chain reg equations gates)
local notation "U" => attach b hd
local notation "V" => attach (put b i) hd

theorem previous (e : d.shape.extra = 0) :
    projected (stage (branch V) fresh (input V)) pr a e =
      projected (stage (branch U) fresh (input U)) pr a e :=
  unchanged (stage (branch U) fresh (input U)) pr a i e

theorem together {m : ℕ} {s s' : Spec 0 n} {t t' : Spec 0 m}
    (x : Plan s) (x' : Plan s') (y : Plan t) (y' : Plan t')
    (hx : projected x pr a rfl = projected x' pr a rfl)
    (hy : projected y pr a rfl = projected y' pr a rfl) :
    sample pr a x y = sample pr a x' y' := by
  change program pr a x = program pr a x' at hx
  change program pr a y = program pr a y' at hy
  unfold sample
  rw [hx,hy]

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionMaskExtra
