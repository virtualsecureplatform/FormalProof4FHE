module
public import FormalProof4FHE.HasteBoots.HayateCheckedPaths

@[expose] public section
/-!
# Transporting chronology across equality of the recorded result

Equality need only hold on the chosen run. In particular the
matching reference input may depend on the byte world.
-/
namespace FormalProof4FHE.HasteBoots.HayateDriverHistory

open InputIndexedOracle (World)
open NativeRootMessage (Digest)
open HayateByteDomain (D X left)
open HayateCommands (Mode Driver verifier)
open HayateCommandRun (setup)
open HayateReference (finish)
open HayateArchive (State result capture boot calls cache)
open HayateInspection (histories)
open HayateXofReader (Verifier run)
open HayateClean (Work)
open HayateProfileBytes (app fits distinct)
open HayateFinitePath (Reads)
open WhirMultiProof (Collision)
open scoped Classical
noncomputable section

variable {m : ℕ} {B S : Type} (v : Verifier m S) (t : ℕ)
    (init : Work (D m) (X m) B → S) (verify : S → Prop)

def seen (z : State m S) :=
  verify z.1 → ¬ Collision (cache z.2) →
    HayateChronology.Seen (cache z.2) ((calls z.2).map (left m))

theorem recorded (ready : Reads v t init verify) :
    Reads (capture v) t (boot init) (fun z => verify z.1) := by
  intro w z pass
  apply HayateArchive.finite
  apply ready
  rw [← HayateArchive.value]
  exact pass

theorem exact :
    histories v t init verify ↔ ∀ w z, seen verify (result v w (init z) t) := by
  have recd (w : World) (s : S) : (result v w s t).2 = HayateArchive.book v w s t := rfl
  simp only [seen,HayateArchive.value,recd,HayateArchive.log,HayateArchive.list,histories,boot]

variable (drv : Driver S) (test : S → Prop)

theorem from_commands (world : World) (input : Digest × S) :
    seen (finish test) (result (verifier m drv) world (HayateCommandRun.begin app input) t) :=
  (exact (verifier m drv) t (setup app (fun _ : Work (D m) (X m) Unit => input))
    (finish test)).mp
      (HayateReference.linked drv app t (fun _ => input) test fits distinct) world
      (Sum.inr (Classical.arbitrary (X m)),())

end
end FormalProof4FHE.HasteBoots.HayateDriverHistory
