module
public import FormalProof4FHE.HasteBoots.WhirHonestMainRelease

@[expose] public section
/-! Adding a disjoint forest may complete internal paths. Once a path
enters that forest, neither cache can resolve a LiftWHIR leaf below it. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestWireForest
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirMultiProof (Cache node child resolve word frozen Pair)
open WhirLiftCache (Group Groups Block column bound descriptor blockAt words)
open WhirCacheAgreement (Extends)
open WhirMainColumns (mask)
open scoped Classical
noncomputable section

structure Forest (old full : Cache) (dead : Digest → Prop) : Prop where
  grows : Extends old full
  zero : dead 0
  absent : ∀ x d, full x = some d → ¬ dead d → old x = some d
  closed : ∀ l j p d, full (node l j p) = some d → dead d → ∀ i, dead (child p i)
  leaves : ∀ ctx i {r : ℕ} (v : Block r 1) d, full (column ctx i v) = some d → ¬ dead d
  roots : ∀ ctx v, old (bound ctx v) = full (bound ctx v)

variable {old full : Cache} {dead : Digest → Prop} (h : Forest old full dead)
include h

private theorem live {d : Digest} (ok : ¬ dead d) {P : Type} (f : P → Input) (z : P) :
    resolve old f z d = resolve full f z d := by
  have eq : (fun p => old (f p) = some d) = (fun p => full (f p) = some d) :=
    funext fun p => propext ⟨h.grows _ _,fun hit => h.absent _ _ hit ok⟩
  exact congrArg (fun t : P → Prop => if a : ∃ p, t p then a.choose else z) eq

private theorem descend {c : Cache} (le : Extends c full) {d : Digest} (ok : dead d)
    (l j i : ℕ) : dead (child (resolve c (node l j) (0,0) d) i) := by
  unfold resolve
  split
  next hit => exact h.closed l j _ d (le _ _ hit.choose_spec) ok i
  next => simp only [child,ite_self]; exact h.zero

private theorem path (root : Digest) (depth n i : ℕ) :
    let a := frozen old root depth n i
    let b := frozen full root depth n i
    a = b ∨ dead a ∧ dead b := by
  induction n generalizing i with
  | zero => exact Or.inl rfl
  | succ n ih =>
    dsimp only
    rw [frozen,frozen]
    rcases ih (i/2) with eq | ⟨a,b⟩
    · rw [eq]
      by_cases bad : dead (frozen full root depth n (i/2))
      · exact Or.inr ⟨descend h h.grows bad _ _ _,descend h (fun _ _ x => x) bad _ _ _⟩
      · rw [live h bad]
        exact Or.inl rfl
    · exact Or.inr ⟨descend h h.grows a _ _ _,descend h (fun _ _ x => x) b _ _ _⟩

private theorem empty {c : Cache} (le : Extends c full) {d : Digest} (ok : dead d)
    (ctx : Digest) (i r : ℕ) : resolve c (column ctx i) (0 : Block r 1) d = 0 := by
  exact dite_eq_right fun hit => h.leaves _ _ hit.choose _ (le _ _ hit.choose_spec) ok

theorem leaf (ctx root : Digest) (depth i r : ℕ) :
    word (column ctx) (0 : Block r 1) old root depth i =
      word (column ctx) 0 full root depth i := by
  unfold word
  rcases path h root depth depth i with eq | ⟨a,b⟩
  · rw [eq]
    by_cases bad : dead (frozen full root depth depth i)
    · rw [empty h h.grows bad,empty h (fun _ _ x => x) bad]
    · exact live h bad _ _
  · rw [empty h h.grows a,empty h (fun _ _ x => x) b]

theorem rows {g r : ℕ} (G : Groups g r) : words G 19 1 old = words G 19 1 full := by
  have same (a : Group) : descriptor a old = descriptor a full := by
    simp only [descriptor,resolve,h.roots]
  funext i j
  simp only [words,blockAt,same,leaf h]

theorem masks (ctx root : Digest) : mask old ctx root = mask full ctx root := by
  funext i
  simp only [mask,leaf h]

end
end FormalProof4FHE.HasteBoots.WhirHonestWireForest
