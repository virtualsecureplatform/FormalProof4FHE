module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeJobHeads

@[expose] public section
/-! Recover the branch parents from just the first three commitments.
The final gate commitment may change when the registry is installed. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeParents
open InputIndexedOracle NativeTranscript
open WhirHonestCompleteInstalled (target selected)
open WhirHonestCompleteWritten (Headers)
open WhirHonestCompiledWriter (Valid trace commitments)
open WhirHonestQuerySchedule (Job fixed plan)
open WhirHonestNativeJobHeads (SeedHeads)
open WhirHonestCommitPlan (context)
open WhirHonestReaderTape (recorded)
open WhirHonestEarlyRoots (Separate)
open WhirLookupRegistration (Branch branch)
open WhirFixedAssignment (Fixed)
noncomputable section

variable {S R : Type} {q g : ℕ} (aux : WhirOodBinding.Auxiliary S R q g)
    (layout : WhirHonestLayout.Layout) (u : Fixed) (w : World) (j : Job u)
local notation "V" => target aux layout u w j
local notation "X" => selected u w j
local notation "rs" => commitments u j.seed w aux layout

theorem roots (sep : Separate layout) (i : Fin 4) (hi : i ≠ 3) :
    commitments V X w aux layout i = rs i := by
  let f := fixed u j
  let y := plan u j
  let t := recorded f y w
  let a := WhirHonestReaderFixed.fixed t f
  let pkg := WhirHonestStageRegistry.entry a.base.d a.base.fuel a.aux w X
  exact (WhirHonestRegistryReplay.roots aux layout a w pkg ⟨le_rfl,le_rfl⟩ X sep i hi).trans
    ((WhirHonestReaderReplay.roots aux layout w f y sep i hi t).trans
      (WhirHonestQueryFixed.roots u j.key j.seed j.b j.d j.pos j.room aux layout w sep i hi))

def Covers :=
  ∀ (b : Branch u.base.br) (d : Branch u.base.ks),
    b.parent = context j.h rs j.h.br (rs 1) →
    d.parent = context j.h rs j.h.ks (rs 2) → SeedHeads u w j b d

theorem installed (sep : Separate layout) (built : ∃ i k, Valid V X w aux layout j.h i k)
    (h : Covers aux layout u w j) :
    ∀ i k, Headers V X w aux layout j.h i k := by
  apply WhirHonestNativeJobHeads.all aux layout u w j built
  intro i k p
  have eq := roots aux layout u w j sep
  let r := commitments V X w aux layout
  apply h
  · change context j.h r j.h.br (r 1) = _
    unfold context r
    rw [eq 0 (by decide),eq 1 (by decide)]
  · change context j.h r j.h.ks (r 2) = _
    unfold context r
    rw [eq 0 (by decide),eq 2 (by decide)]

end
end FormalProof4FHE.HasteBoots.WhirHonestNativeParents
