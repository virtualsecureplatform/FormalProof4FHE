module
public import FormalProof4FHE.HasteBoots.WhirReplayPool

@[expose] public section
/-! Account for alternate WHIR cases via one input on the selector's
actual path. Restore replies in order of first read, treating hash
and stream observations as reads of the same input. -/
namespace FormalProof4FHE.HasteBoots.WhirInputSwitch
open InputIndexedOracle MeasureTheory
open WhirLogSelection (Case Trace seen)
open WhirLifetimeSearch (output prefixAt path on_path member)
open WhirReplayPool (pool options)
open WhirSelectionBias (force)
open WhirAuxFinish (cell)
open WhirMerkleCache (keys)
open WhirPreludeCases (logs tape)
open OracleMachine (Command)
open scoped Classical
noncomputable section

def key : Coordinate → Input
  | .inl (x,_) => x
  | .inr (x,_) => x

theorem observed (l : Trace) (i : Coordinate) (hi : i ∈ seen l) :
    key i ∈ keys l := by
  cases i with
  | inl p => exact WhirAdaptiveInputs.touched l p.1 p.2 hi
  | inr p =>
    obtain ⟨o,ho,m⟩ := Finset.mem_biUnion.mp hi
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ho)
    cases a <;> simp [WhirSharedMachine.view,ObservationReplay.coordinates] at m

/-- Undo only bytes present on the actual selector path. -/
def restore (l r : Trace) (prior : List Input) (w : World) : World := fun i =>
  if i ∈ seen l ∧ key i ∈ prior then w i else force r w i

theorem initial (l r : Trace) (w : World) : restore l r [] w = force r w := by
  funext i
  simp [restore]

theorem restored (l r : Trace) (w : World) (hw : w ∈ cell l) :
    restore l r (keys l) w ∈ cell l := by
  intro i hi
  exact (show restore l r (keys l) w i = w i from
    ite_eq_left ⟨hi,observed l i hi⟩).trans (hw i hi)

/-- A changed byte belongs to both logs and carries a different value.
The same key cannot contribute at any later occurrence. -/
theorem difference {l r : Trace} {prior : List Input} {x : Input} {w : World}
    (hw : w ∈ cell l) (i : Coordinate)
    (ne : restore l r prior w i ≠ restore l r (prior ++ [x]) w i) :
    i ∈ seen l ∩ seen r ∧ key i = x ∧ x ∉ prior ∧ tape l i ≠ tape r i := by
  have hl : i ∈ seen l := by
    by_contra h
    exact ne (by simp [restore,h])
  have hr : i ∈ seen r := by
    by_contra h
    exact ne (by simp [restore,force,h])
  have k : key i = x := by
    by_contra h
    exact ne (by simp [restore,h])
  have fresh : x ∉ prior := fun h => ne (by simp [restore,k,h])
  refine ⟨Finset.mem_inter.mpr ⟨hl,hr⟩,k,fresh,?_⟩
  intro same
  exact ne (by simp [restore,hl,k,fresh,force,hr,hw i hl,same])

theorem transition {P : List Input → Prop} (xs : List Input)
    (first : P []) (last : ¬ P xs) :
    ∃ pre x post, xs = pre ++ x :: post ∧ P pre ∧ ¬ P (pre ++ [x]) := by
  induction xs generalizing P with
  | nil => exact (last first).elim
  | cons x xs ih =>
    by_cases h : P [x]
    · obtain ⟨pre,y,post,eq,a,b⟩ := ih (P := fun ys => P (x :: ys)) h last
      exact ⟨x :: pre,y,post,by rw [eq]; rfl,a,b⟩
    · exact ⟨[],x,xs,rfl,first,h⟩

variable {S : Type} (step : S → Command S Case) (start : S) (q : ℕ)

def switches (l : Trace) (x : Input) (c : Case) :=
  ∃ pre post, keys l = pre ++ x :: post ∧
    ∃ r ∈ logs (c.withMode true).verifier, ∃ w ∈ cell l,
      output step start q (restore l r pre w) = .inr c ∧
      output step start q (restore l r (pre ++ [x]) w) ≠ .inr c

def alternatives (l : Trace) (x : Input) :=
  (options step start q).filter (switches step start q l x)

theorem changed {l : Trace} {x : Input} {c : Case}
    (h : c ∈ alternatives step start q l x) :
    ∃ pre post, keys l = pre ++ x :: post ∧ x ∉ pre ∧
      ∃ r ∈ logs (c.withMode true).verifier, ∃ i ∈ seen l ∩ seen r,
        key i = x ∧ tape l i ≠ tape r i := by
  obtain ⟨pre,post,eq,r,m,w,hw,yes,no⟩ := (Finset.mem_filter.mp h).2
  have diff : restore l r pre w ≠ restore l r (pre ++ [x]) w :=
    fun same => no (same ▸ yes)
  obtain ⟨i,ne⟩ := Function.ne_iff.mp diff
  obtain ⟨hi,k,fresh,values⟩ := difference hw i ne
  exact ⟨pre,post,eq,fresh,r,m,i,hi,k,values⟩

theorem locate (w : World) (c : Case) (hc : c ∈ pool step start q w)
    (other : output step start q w ≠ .inr c) :
    let l := path (prefixAt step start q) w
    ∃ x ∈ keys l, c ∈ alternatives step start q l x := by
  intro l
  obtain ⟨r,m,ok⟩ := (WhirReplayPool.member step start q w c).mp hc
  let p := prefixAt step start q
  have mem := member p w
  have hw : w ∈ cell l := (on_path p _ mem w).mpr rfl
  let P := fun pre => output step start q (restore l r pre w) = .inr c
  have first : P [] := by unfold P; rw [initial]; exact ok
  have last : ¬ P (keys l) := by
    have same := WhirLogSelection.fixed p l mem _ (restored l r w hw)
    rw [← WhirLogSelection.fixed p l mem w hw] at same
    exact fun h => other (same.symm.trans h)
  obtain ⟨pre,x,post,eq,yes,no⟩ := transition _ first last
  exact ⟨x,by rw [eq]; simp,Finset.mem_filter.mpr
    ⟨(Finset.mem_filter.mp hc).1,pre,post,eq,r,m,w,hw,yes,no⟩⟩

end
end FormalProof4FHE.HasteBoots.WhirInputSwitch
