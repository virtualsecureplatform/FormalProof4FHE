module
public import FormalProof4FHE.HasteBoots.WhirInputSwitch

@[expose] public section
/-! Decide whether restoring one input can change the selector's
choice using finite logs, without quantifying over background tapes. -/
namespace FormalProof4FHE.HasteBoots.WhirSwitchLogs
open InputIndexedOracle
open WhirLogSelection (Trace Case seen chosen fixed record)
open WhirLifetimeSearch (output prefixAt path on_path member)
open WhirInputSwitch (switches restore)
open WhirMerkleCache (keys)
open WhirAuxFinish (cell)
open WhirPreludeCases (logs tape)
open OracleMachine (Command)
open scoped Classical
noncomputable section

/-- Outside the actual log, both hybrid runs agree on every coordinate.
Use the first hybrid log when both supply the byte. -/
def merge (l a b : Trace) : World := fun i =>
  if i ∈ seen l then tape l i else if i ∈ seen a then tape a i else tape b i

theorem original (l a b : Trace) : merge l a b ∈ cell l := fun _ h => ite_eq_left h

theorem preserves {l r a b : Trace} {pre post : List Input} {w : World}
    (hw : w ∈ cell l) (ha : restore l r pre w ∈ cell a) (hb : restore l r post w ∈ cell b) :
    restore l r pre (merge l a b) ∈ cell a ∧ restore l r post (merge l a b) ∈ cell b := by
  have same (u : List Input) (i : Coordinate) (m : i ∈ seen a ∨ i ∈ seen b) :
      restore l r u (merge l a b) i = restore l r u w i := by
    by_cases hl : i ∈ seen l
    · simp [restore,merge,hl,WhirSelectionBias.force,hw i hl]
    by_cases hr : i ∈ seen r
    · simp [restore,WhirSelectionBias.force,hl,hr]
    by_cases h : i ∈ seen a
    · have eq := ha i h
      simp [restore,WhirSelectionBias.force,hl,hr] at eq
      simp [restore,WhirSelectionBias.force,merge,hl,hr,h,eq]
    · have eq := hb i (m.resolve_left h)
      simp [restore,WhirSelectionBias.force,hl,hr] at eq
      simp [restore,WhirSelectionBias.force,merge,hl,hr,h,eq]
  exact ⟨fun i h => (same pre i (.inl h)).trans (ha i h),
    fun i h => (same post i (.inr h)).trans (hb i h)⟩

variable {S : Type} (step : S → Command S Case) (start : S) (q : ℕ)

/-- Candidate prefixes are drawn from the actual input list. Both
hybrid logs come from the same finite selector program. -/
def test (l : Trace) (x : Input) (c : Case) : Prop :=
  let p := prefixAt step start q
  ∃ j ∈ Finset.range (keys l).length, (keys l)[j]? = some x ∧
    ∃ r ∈ logs (c.withMode true).verifier,
    ∃ a ∈ logs (record p), ∃ b ∈ logs (record p),
      chosen p a = .inr c ∧ chosen p b ≠ .inr c ∧
      restore l r ((keys l).take j) (merge l a b) ∈ cell a ∧
      restore l r ((keys l).take j ++ [x]) (merge l a b) ∈ cell b

theorem exact_test (l : Trace) (x : Input) (c : Case) :
    switches step start q l x c ↔ test step start q l x c := by
  let p := prefixAt step start q
  constructor
  · rintro ⟨pre,post,eq,r,m,w,hw,yes,no⟩
    let u := restore l r pre w
    let v := restore l r (pre ++ [x]) w
    have ha := (on_path p _ (member p u) u).mpr rfl
    have hb := (on_path p _ (member p v) v).mpr rfl
    have cut : (keys l).take pre.length = pre := by rw [eq]; simp
    refine ⟨pre.length,Finset.mem_range.mpr (by rw [eq]; simp),by rw [eq]; simp,
      r,m,_,member p u,_,member p v,(fixed p _ (member p u) u ha).symm.trans yes,
      fun h => no ((fixed p _ (member p v) v hb).trans h),?_⟩
    rw [cut]
    exact preserves hw ha hb
  · rintro ⟨j,hj,hx,r,m,a,ma,b,mb,yes,no,ha,hb⟩
    have h := Finset.mem_range.mp hj
    have cut : keys l = (keys l).take j ++ x :: (keys l).drop (j+1) := by
      have split := List.drop_eq_getElem_cons h
      rw [List.getElem?_eq_getElem h,Option.some.injEq] at hx
      rw [← hx,← split,List.take_append_drop]
    exact ⟨_,_,cut,r,m,merge l a b,original _ _ _,(fixed p a ma _ ha).trans yes,
      fun out => no ((fixed p b mb _ hb).symm.trans out)⟩

end
end FormalProof4FHE.HasteBoots.WhirSwitchLogs
