module
public import FormalProof4FHE.HasteBoots.HayateLookupPoint
public import FormalProof4FHE.HasteBoots.HayateScalarPull

@[expose] public section
/-!
# Terminal projection over the real gates

Match a single matrix query to the local coordinates of the GKR
point. Read one sextic scalar per source and gate at this query.
Require the completed child's vector to encode their weighted sum.
A direct one-gate request uses the retained position of each alias.
No extra evaluations are supplied for padding gates.
-/
namespace FormalProof4FHE.HasteBoots.HayateGateProjection

open HayateGoldSix (K)
open HayateProfiles (Tape)
open HayateLocations (Version)
open HayateReadRows (Plan)
open HayateDeferredLayout (Source)
open HayateDeferredStages (Slot queries ntt)
open HayateDeferredBytes (Question)
open HayateLookupPoint (time coords full layout gates)
open HayateFirstSource (count ids table pos)
open HayateTerminalAnswers (Column Answers Each field rows)
open HayateTerminalMessages (start finished Posted)
open HayateScalarQuery (Broadcast)
open HayateScalarMatrix (vector)
open HayateHistory (Page)
open HayateCandidates (Row)
open HayateOpening (weights)
open WhirSharedSumcheck (folds)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000

variable {r k e : ℕ} {p : Plan r} {ver : Version} {lift : Bool} {l : List Tape}

def whereAt (p : Plan r) (ver : Version) (lift : Bool) (k g j : ℕ) :=
  if HayateStageOrder.direct ver k then pos p (ids lift) (table lift j)
  else count lift*g+j

def Query (u : Source p) (lift : Bool) (k e : ℕ) (l : List Tape) :=
  ∃ (s : Slot u) (q : Question), s.val = start lift k + 2 ∧
    (ntt u s).isSome = false ∧ (queries u s).val = [q] ∧ Broadcast q (coords lift k e l)

abbrev Values (lift : Bool) (k : ℕ) := Fin k → Fin (count lift) → K

def Local (p : Plan r) (ver : Version) (v : Answers) (a : Values lift k) :=
  ∀ g j, ∃ w, v (start lift k + 2) (whereAt p ver lift k g.val j.val) 0 w ∧
    field w = vector (a g j)

def weighted (x : List K) (f : Fin k → K) := ∑ g : Fin k, weights x g.val * f g

def target (l : List Tape) (e : ℕ) (a : Values lift k) (j : Fin (count lift)) :=
  weighted (gates lift k e l) (fun g => a g j)

def Encoded (l : List Tape) (e : ℕ) (a : Values lift k) (c : Column) :=
  Each (count lift) c fun j w =>
    w.val.length = 8 ∧ ∀ h : j < count lift, field w = vector (target l e a ⟨j,h⟩)

def PostedSum (z : Page) (l : List Tape) (e : ℕ) (a : Values lift k) :=
  Posted (finished z lift) "Mult-GKR terminal sources v1" 0 rows (Encoded l e a)

def Checked (p : Plan r) (ver : Version) (lift : Bool) (k e : ℕ) (z : Page)
    (l : List Tape) (v : Answers) :=
  ∃ a : Values lift k, Local p ver v a ∧ PostedSum z l e a

theorem one (a : Values lift 1) (j : Fin (count lift)) : target l 0 a j = a 0 j := by
  simp [target,(HayateLookupPoint.direct lift l).2,weighted,weights]

theorem padded (size : k ≤ 2^e) (f : Fin k → K) (a : ℕ → Row)
    (values : ∀ i : Fin k, f i = folds (coords lift k e l) (a i.val) 0)
    (zero : ∀ i, k ≤ i → i < 2^e → a i = 0) :
    weighted (gates lift k e l) f =
      folds (full lift k e l)
        (HayateStack.stack (layout lift e).split e a) 0 := by
  let x := full lift k e l
  let b := layout lift e
  have fit : b.split + b.gates ≤ x.length := HayateLookupPoint.fits lift k e l
  have width : (b.index x).length = e := (HayateLookupPoint.length lift k e l).2
  have h := HayateStack.padded (x.take b.split) (b.index x) ((x.drop b.split).drop b.gates)
    a k (by rw [width]; exact size) (by rw [width]; exact zero)
  rw [b.split_eq,List.length_take,min_eq_left (by omega),width,← Fin.sum_univ_eq_sum_range] at h
  refine Eq.trans ?_ h.symm
  exact Finset.sum_congr rfl fun i _ => congrArg (_ * ·) (values i)

end
end FormalProof4FHE.HasteBoots.HayateGateProjection
