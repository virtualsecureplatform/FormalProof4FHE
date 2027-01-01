module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFeedbackTerminals

@[expose] public section
/-! Relate first-seen Rust groups to physical row addresses, including separately allocated singleton groups. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open NativeRootMessage (Digest)
open WhirTableSlots (Tables count slot key)
open WhirTableRows (globalRow)
open Circuit.Replay.Sheet (address Address)
open Directory (Group Slot rep height width layout owner)
open NativeBatch.Engine (Context)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 32000

namespace Aliases
variable {n cap r : ℕ} {a : Tables n} {ok : WhirTableSlots.Valid a cap}
    {fit : cap < 2^64} {store : Wire.Registry} {i j : Fin n}
    {p : HayateReadRows.Plan r} {c : Context p}

theorem row_eq {m n : ℕ} {s : Fin m} {t : Fin n} (h : m = n) (e : s.val = t.val) :
    (⟨m,s⟩ : Σ w, Fin w) = ⟨n,t⟩ := by
  subst n
  rw [Fin.ext e]

theorem placed (g : Directory.Group a) (s : Fin (WhirTableSlots.count a (rep a g))) (u : Fin (height a ok g s)) :
    address (layout a ok) (globalRow a (owner a ok ⟨g,s⟩) u) =
      ((a.desc (owner a ok ⟨g,s⟩)).tree,
        ⟨width a ok g,finSigmaFinEquiv (n := height a ok g) ⟨s,u⟩⟩) := by
  let pos := finSigmaFinEquiv (n := height a ok g) ⟨s,u⟩
  have eq : (layout a ok).index ⟨g,pos⟩ = globalRow a (owner a ok ⟨g,s⟩) u :=
    Fin.ext ((Directory.offset a ok g s u).trans
      (WhirTableRows.global_offset a (owner a ok ⟨g,s⟩) u).symm)
  rw [←eq,address,(layout a ok).index.symm_apply_apply,Directory.owner_tree]
  rfl

theorem singleton (one : WhirTableSlots.count a i = 1) (u : Fin (a.rows i)) :
    address (layout a ok) (globalRow a i u) = ((a.desc i).tree,⟨a.rows i,u⟩) := by
  obtain ⟨⟨g,s⟩,rfl⟩ := (Directory.owner_bijective a ok).surjective i
  have card : WhirTableSlots.count a (rep a g) = 1 :=
    (ok.agree _ _ (WhirTableSlots.member a ok (rep a g) s).1.symm).trans one
  have size : width a ok g = height a ok g s := by
    apply Finset.sum_eq_single
    · intro t _ ne
      exact False.elim (ne (Fin.ext (by omega)))
    simp
  rw [placed (ok := ok) g s u]
  refine Prod.ext rfl (row_eq size ?_)
  have off : WhirTableRows.offset (height a ok g) s = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    have := j.isLt
    have := s.isLt
    omega
  exact (finSigmaFinEquiv_apply (n := height a ok g) ⟨s,u⟩).trans
    (congrArg (· + u.val) off |>.trans (zero_add _))

end Aliases

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
