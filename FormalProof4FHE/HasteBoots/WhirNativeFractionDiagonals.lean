module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionSender

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionDiagonals

open WhirOtp (Memory)
open WhirLookupRegistration (Setup)
open WhirHonestPointers (Plan input words Routed matchesInput agrees)
open WhirHonestEntries (row physicalTables)
open WhirGkrLayout (Chain)
open WhirGkrTerminal (Data)
open WhirHonestChainWriter (write Flags leaves fractions)
open WhirHonestDenominators (Good exact_tree)
open WhirHonestLookupReplay (reg)
open WhirGkrBooks (schema evaluate evaluated)
open WhirStageReader (Branch Spec)
open WhirGkrTree (leaf Root)
open WhirHonestMultiplicity (Equations separated prepare)
open WhirHonestMatrix (dot)
open WhirHonestBaseRows (claim multiplicity)
open WhirMultiplicity (vector)
noncomputable section

variable {s : Setup} {n m r : ℕ} (c : Chain s n m)
    (a : Memory) (x : Plan s r) (f : Flags s)
    {chain : Chain s n m} {d : Data s} {cfg : Spec d.shape.extra r}
    (b : Branch chain d cfg)
local notation "C" => write c a x f
local notation "T" => physicalTables b x.v
local notation "Reg" => reg C
local notation "M" => row (input x) a

/-- The guard and the public layout suffice for the lookup equations.
The mask opening of the terminal stage is not needed here. -/
theorem equations (desc : x.desc = schema d) (route : Routed x b)
    (nz : Good c a x f) : Equations Reg a M := by
  have matchEq := matchesInput x b desc route
  have orig : leaves c x = leaf C d T := by
    unfold leaves
    rw [desc]
    exact evaluated C d T (words x) (agrees x b route)
  have root : Root C d T a := by
    apply WhirHonestEntries.root a d T C f.evals
    funext i j
    have e : (Fin.elim0 : Fin 0 → WhirGoldFour.K) =
        fun l : Fin 0 => WhirGkrTerminal.coordinates C 0 (Nat.zero_le _) l.succ :=
      funext fun l => Fin.elim0 l
    change WhirHonestPointers.top x a c.stage.draws f.evals i j = _
    unfold leaves at orig
    simp only [WhirHonestPointers.top,orig,e,WhirHonestEntries.words,WhirHonestEntries.values]
    fin_cases j <;> rfl
  have valid : WhirHonestFractions.Valid C a := by
    intro i
    have test := (exact_tree c a x f).mp nz i
    rw [orig] at test
    exact WhirHonestFractionWords.read _ i C a root test (fractions c a x f i)
  rw [WhirHonestEntries.generated _ _ _ _ matchEq]
  exact (WhirHonestFractions.checks C d T a x.tail valid root
    (WhirHonestEntries.member _ _ _ matchEq)).2

theorem diagonal (desc : x.desc = schema d) (route : Routed x b)
    (nz : Good c a x f) (j : Fin 4) :
    dot (prepare j a M (Reg).off (Reg).length) (vector Reg j) = claim a Reg :=
  WhirHonestWire.diagonal Reg j a 0 _ _ ((separated Reg j a M).mpr
    (equations c a x f b desc route nz)) (multiplicity a 0 Reg)

open WhirHonestRegisteredPlan (Member plan routed)
open WhirJointSource (Values)
variable (v : Values r) (tail : Memory) (ok : Member b v)
local notation "P" => plan b v tail ok
local notation "R" => reg (write c a P f)

theorem registered (nz : Good c a P f) (j : Fin 4) :
    dot (WhirHonestMultiplicity.row j a (row (input P) a) s) (vector R j) = claim a R :=
  diagonal c a P f b rfl (routed b v tail ok) nz j

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionDiagonals
