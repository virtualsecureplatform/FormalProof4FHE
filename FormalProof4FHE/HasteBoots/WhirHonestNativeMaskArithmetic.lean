module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeMaskWritten
public import FormalProof4FHE.HasteBoots.WhirHonestNativeMaskCase

@[expose] public section
/-! Compute the arithmetic stage at the selected root from the recorded job. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeMaskArithmetic
open InputIndexedOracle NativeTranscript
open WhirFixedAssignment (Fixed compiled)
open WhirHonestQuerySchedule (Job fixed plan)
open WhirHonestCompleteInstalled (target selected)
open WhirHonestReaderTape (recorded)
open WhirHonestRegistryReplay (key)
open WhirHonestNativeMaskCase (parent)
open WhirHonestQuerySelector (installed)
open WhirHonestPackageRun (Output)
open WhirRootRegistration (packets root)
open WhirStageReader (make)
open WhirPbsPlacement (package Fits)
open WhirPbsHonest (honest)
open WhirAuxFork (Parent)
open WhirHonestStageRegistry (entry)
noncomputable section

abbrev Stage (u : Fixed) := WhirLiftTerminal.Stage u.base.br u.base.ks u.base.n u.base.m u.base.k

private theorem place (v : Fixed) (z : Parent) (p : Output v)
    (eq : packets v.base.reg z = p)
    (room : Fits p v.claim (honest v.claim v.aux (v.wiring (root z)))) :
    make (packets (compiled v).reg z) =
      make (package p v.claim (honest v.claim v.aux (v.wiring (root z))) room) := by
  subst p
  rfl

variable (u : Fixed) (j : Job u) (w : World)
local notation "T" => recorded (fixed u j) (plan u j) w
local notation "F" => WhirHonestReaderFixed.fixed T (fixed u j)
local notation "Y" => selected u w j
local notation "E" => entry u.base.d u.base.fuel u.aux w Y

def arithmetic : Stage u := make (package E u.claim (honest u.claim u.aux (u.wiring j.key))
  ((fixed u j).room j.key))

variable {S R : Type} {q g : ℕ} (aux : WhirOodBinding.Auxiliary S R q g)
    (l : WhirHonestLayout.Layout)
local notation "V" => target aux l u w j
local notation "P" => parent u j w aux l

theorem atRoot (z : Parent) (eq : root z = key aux l u w) :
    make (packets (compiled V).reg z) = arithmetic u j w :=
  place V z E (WhirHonestRegistryPlacement.selected F (key aux l u w) E
    ⟨le_rfl,le_rfl⟩ z eq) ((fixed u j).room j.key)

theorem rootAt (first : WhirHonestRecipeSelection.FirstOnly l) :
    root P = key aux l u w :=
  WhirHonestRegistryReplay.selected aux l F w E ⟨le_rfl,le_rfl⟩ Y first j.h.header

theorem atParent (first : WhirHonestRecipeSelection.FirstOnly l) :
    make (packets (compiled (installed aux l u w j)).reg P) = arithmetic u j w :=
  atRoot u j w aux l P (rootAt u j w aux l first)
end
end FormalProof4FHE.HasteBoots.WhirHonestNativeMaskArithmetic
