module
public import FormalProof4FHE.HasteBoots.WhirHonestCompiledFields

@[expose] public section
/-! Finish the remaining folds using only the registered openings.
Compute one clear vector per root and mask each occurrence separately. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestBank
open WhirOtp (Memory)
open WhirLookupRegistration (Setup)
open WhirGkrLayout (Chain)
open WhirGkrTerminal (Data)
open WhirStageReader (Spec Branch lift)
open WhirLiftSource (Rep original entry expand)
open WhirUsedSources (Id rep source)
open WhirHonestPayload (Source Consistent values)
open WhirHonestPhysical (physicalRows lower bank)
open WhirHonestEntries (physicalTables)
open WhirPulled (Lane clear)
noncomputable section

variable {s : Setup} {n m r : ℕ} {c : Chain s n m} {d : Data s}
    {cfg : Spec d.shape.extra r} (a : Memory) (b : Branch c d cfg)

def representative (i : Id d.bank) : Rep d :=
  ⟨rep d.bank i,WhirUsedSources.fixed d.bank i⟩

def finish (i : Rep d) :=
  let z := lift b
  let xs := (original c d).toList.drop z.depth
  MatrixFold.foldAll xs (expand xs (z.layout i) (fun j => clear (entry (z.rows i) j) a))

def write (i : Id d.bank) (k : Lane d.shape.extra) :=
  finish a b (representative i) k + a ((source d.bank i).off+k.val)

theorem shared {i j : Id d.bank} (eq : d.bank.root i = d.bank.root j) :
    representative (d := d) i = representative (d := d) j :=
  Subtype.ext ((WhirUsedSources.shared d.bank).mpr eq)

theorem opened (i : Id d.bank) (k : Lane d.shape.extra) :
    write a b i k - a ((source d.bank i).off+k.val) = finish a b (representative i) k :=
  add_sub_cancel_right _ _

variable (src : Source cfg.book) (gamma : WhirGoldFour.K)

theorem folded (ok : Consistent cfg.book src a gamma)
    (written : b.payload.values = values cfg.book src a) (i : Rep d) :
    finish a b i = (original c d).fold (physicalTables b src.v (d.bank.root i.val)) := by
  let z := lift b
  have eq := WhirLiftPhysical.rows c d z (physicalRows b src.v) i
  have low : WhirLiftPhysical.folded c d z (physicalRows b src.v) i =
      fun j => clear (entry (z.rows i) j) a := funext (lower a b src gamma ok written i)
  rw [low] at eq
  rw [PackedSumcheckSubclaim.Query.fold_eq_list,WhirLiftSource.cut z.depth]
  exact congrArg (MatrixFold.foldAll ((original c d).toList.drop z.depth)) eq.symm

theorem correct (ok : Consistent cfg.book src a gamma)
    (written : b.payload.values = values cfg.book src a) :
    write a b = bank a b src.v := by
  funext i k
  rw [write,folded a b src gamma ok written,representative]
  simp only [WhirUsedSources.same_root,bank]

def install : Data s :=
  { d with bank := {d.bank with masked := write a b} }

def branch : Branch c (install a b) cfg :=
  ⟨⟨b.reg.depth,b.reg.fits,b.reg.width,b.reg.count,b.reg.layout,b.reg.row,
     b.reg.query,b.reg.low,b.reg.off,b.reg.cap,b.reg.ref,b.reg.route,b.reg.number,b.reg.address⟩,
    b.payload⟩

theorem installed (ok : Consistent cfg.book src a gamma)
    (written : b.payload.values = values cfg.book src a) :
    (install a b).bank.masked = bank a (branch a b) src.v :=
  correct a (branch a b) src gamma ok written

theorem stable : install a (branch a b) = install a b := rfl

end
end FormalProof4FHE.HasteBoots.WhirHonestBank
