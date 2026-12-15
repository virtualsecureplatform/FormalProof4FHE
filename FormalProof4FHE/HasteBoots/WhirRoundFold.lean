module
public import FormalProof4FHE.HasteBoots.WhirRoundCheck
public import FormalProof4FHE.HasteBoots.WhirConcreteDomain
public import FormalProof4FHE.HasteBoots.WhirCosetEvaluation

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirRoundFold
open WhirParameters (round7Aux4M15C128Schedule)
open WhirGoldFour (K two)
open WhirCosetEvaluation (domain addr value inverses allowed collisions)
open WhirSharedSumcheck (folds)
open WhirCosetFold (Block)
open WhirRoundCheck (Prefix passes contextAt)
open WhirRoundSequence
open InputIndexedOracle MeasureTheory
open scoped Classical
noncomputable section

variable (i : Fin 4)
abbrev sched := round7Aux4M15C128Schedule
def bits := WhirClassicalRounds.indexBits sched i.val
def lanesLog := WhirClassicalRounds.factor sched i.val
def degreeLog := sched.roundVars i.val - lanesLog i
def queries := WhirClassicalRounds.draws sched i.val
def root := WhirConcreteDomain.generator ^ (2^i.val)

theorem dimensions : 0 < bits i + lanesLog i ∧ bits i + lanesLog i ≤ 64 ∧
    i.val + (bits i + lanesLog i - 1) = 16 := by
  fin_cases i <;> decide

theorem half : root i ^ (2^(bits i + lanesLog i - 1)) = -1 := by
  rw [root,← pow_mul,← pow_add,(dimensions i).2.2]
  exact WhirConcreteDomain.half

structure Data where
  blocks : Fin (2^bits i) → Block K (lanesLog i)
  challenge : Fin (lanesLog i) → K
  target : ℕ → K

variable (x : Data i)

def passing := Finset.univ.filter fun j : Fin (2^bits i) =>
  WhirCosetFold.fold (inverses (root i) (lanesLog i) j) (lanesLog i) (x.blocks j) x.challenge =
    value (degreeLog i) x.target (domain (root i ^ (2^lanesLog i)) (bits i) j)

def errors (a : ℕ → K) := Finset.univ.filter fun j : Fin (2^bits i) =>
  ¬ ∀ k, x.blocks j k = value (degreeLog i + lanesLog i) a
    (domain (root i) (bits i + lanesLog i) (addr j k))

def correct (a : ℕ → K) := ∀ u < 2^degreeLog i,
  x.target u = folds (List.ofFn x.challenge) a u

def bad (e : ℕ) := ∃ a, (errors i x a).card ≤ e ∧ ¬ correct i x a

theorem card (e : ℕ) (h : bad i x e) :
    (passing i x).card ≤ e + (2^degreeLog i - 1) := by
  obtain ⟨a,ha,ne⟩ := h
  have width := (dimensions i).2.1
  let xs := domain (root i ^ (2^lanesLog i)) (bits i)
  let coll := collisions (degreeLog i) x.target (folds (List.ofFn x.challenge) a) xs
  have sub : passing i x ⊆ errors i x a ∪ coll := by
    intro j hj
    apply allowed two width (half i) _ _ _ _ ne
    refine ⟨x.blocks j,?_,(Finset.mem_filter.mp hj).2⟩
    exact fun ok => Classical.byContradiction fun no => ok (Finset.mem_filter.mpr ⟨Finset.mem_univ _,no⟩)
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add ha (WhirCosetEvaluation.count _ _ _
      (WhirCosetEvaluation.injective two width (dimensions i).1 (half i)))))

structure Strategy where
  difficulty : ℕ
  grind : difficulty = 17 ∨ difficulty = 18
  before : State → WhirSequentialQueries.Steps
  data : Prefix → Data i

variable (s : Strategy i) (plan : Schedule)

def round : Round where
  b := s.difficulty
  grind := s.grind
  bits := bits i
  fits := (Nat.le_add_right _ _).trans (dimensions i).2.1
  count := queries i
  before := s.before
  good := fun st a => passing i (s.data (st,a))

def missed (e : ℕ) : Set World :=
  {w | bad i (s.data (contextAt (round i s) plan w)) e ∧ passes (round i s) plan w}

theorem risk (e security : ℕ)
    (size : (((e + (2^degreeLog i - 1) : ℕ) : ℚ) / 2^bits i)^queries i ≤ 1 / 2^security) :
    law (missed i s plan e) ≤ 1 / 2^security :=
  WhirRoundCheck.small (round i s) plan (fun z => bad i (s.data z) e)
    _ security size (fun z h => card i (s.data z) e h)

end
end FormalProof4FHE.HasteBoots.WhirRoundFold
