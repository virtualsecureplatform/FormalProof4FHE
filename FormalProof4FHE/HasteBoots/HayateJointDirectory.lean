module
public import FormalProof4FHE.HasteBoots.HayateJointRecovery
public import FormalProof4FHE.HasteBoots.WhirTableInput

@[expose] public section
/-! The projected directory visits groups in first-seen order. Slots
select tables within a group, while the vector of coefficients uses
the caller's table order. The two traversals are permutations even for
repeated singleton roots and tables with unequal physical row counts. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open WhirTableSlots (Tables key slot member table)
open NativeRootMessage (Digest)

structure Layout (n : ℕ) where
  groups : ℕ
  width : Fin groups → ℕ
  root : Fin groups → Digest
  positive : ∀ g, 0 < width g
  index : (Σ g, Fin (width g)) ≃ Fin n

namespace Directory
variable {t cap : ℕ} (a : Tables t) (ok : WhirTableSlots.Valid a cap)

abbrev Group := Fin (WhirTableSlots.order a).length

theorem exists_table (g : Group a) : ∃ i, key a i = (WhirTableSlots.order a).get g := by
  have mem := List.get_mem (WhirTableSlots.order a) g
  simpa [WhirTableSlots.order,List.mem_ofFn] using mem

def rep (g : Group a) : Fin t := (exists_table a g).choose
theorem key_rep (g : Group a) : key a (rep a g) = (WhirTableSlots.order a).get g :=
  (exists_table a g).choose_spec

def group (i : Fin t) : Group a := ⟨WhirTableSlots.index a i,WhirTableSlots.lt a i⟩
theorem group_key (i : Fin t) : (WhirTableSlots.order a).get (group a i) = key a i :=
  List.idxOf_get (WhirTableSlots.lt a i)

abbrev Slot := Σ g : Group a, Fin (WhirTableSlots.count a (rep a g))
def owner (s : Slot a) := table a ok (rep a s.1) s.2

theorem owner_group (s : Slot a) : group a (owner a ok s) = s.1 := by
  have nd : (WhirTableSlots.order a).Nodup := by simp [WhirTableSlots.order,List.nodup_dedup]
  exact nd.get_inj_iff.mp ((group_key a _).trans
    ((member a ok (rep a s.1) s.2).1.trans (key_rep a s.1)))

theorem owner_slot (s : Slot a) : slot a (owner a ok s) = s.2.val :=
  (member a ok (rep a s.1) s.2).2

theorem owner_bijective : Function.Bijective (owner a ok) := by
  constructor
  · rintro ⟨g,i⟩ ⟨h,j⟩ eq
    have same : g = h := (owner_group a ok ⟨g,i⟩).symm.trans
      ((congrArg (group a) eq).trans (owner_group a ok ⟨h,j⟩))
    subst h
    have ij : i = j := Fin.ext ((owner_slot a ok ⟨g,i⟩).symm.trans
      ((congrArg (slot a) eq).trans (owner_slot a ok ⟨g,j⟩)))
    rw [ij]
  · intro i
    have eq := (key_rep a (group a i)).trans (group_key a i)
    let s : Fin (WhirTableSlots.count a (rep a (group a i))) :=
      ⟨slot a i, (ok.range i).trans_eq (ok.agree _ _ eq).symm⟩
    refine ⟨⟨group a i,s⟩,?_⟩
    exact ok.distinct _ _ ((member a ok _ s).1.trans eq) (member a ok _ s).2

def slots : Slot a ≃ Fin t := Equiv.ofBijective (owner a ok) (owner_bijective a ok)

def height (g : Group a) (s : Fin (WhirTableSlots.count a (rep a g))) := a.rows (owner a ok ⟨g,s⟩)

def width (g : Group a) := ∑ s, height a ok g s

def permutation : (Σ g : Group a, Fin (width a ok g)) ≃ Fin (∑ i, a.rows i) :=
  (Equiv.sigmaCongrRight fun g => (finSigmaFinEquiv (n := height a ok g)).symm).trans
    ((Equiv.sigmaAssoc (fun g s => Fin (height a ok g s))).symm.trans
      ((Equiv.sigmaCongrLeft (β := fun i => Fin (a.rows i)) (slots a ok)).trans
        (finSigmaFinEquiv (n := a.rows))))

theorem offset (g : Group a) (s : Fin (WhirTableSlots.count a (rep a g))) (l : Fin (height a ok g s)) :
    (permutation a ok ⟨g,finSigmaFinEquiv (n := height a ok g) ⟨s,l⟩⟩).val =
      WhirTableRows.offset a.rows (owner a ok ⟨g,s⟩) + l.val := by
  let reroute := fun p : Σ s, Fin (height a ok g s) =>
    finSigmaFinEquiv (n := a.rows) ⟨owner a ok ⟨g,p.1⟩,p.2⟩
  refine (congrArg (fun p => (reroute p).val) ((finSigmaFinEquiv (n := height a ok g)).symm_apply_apply
    ⟨s,l⟩)).trans ?_
  exact finSigmaFinEquiv_apply (n := a.rows) ⟨owner a ok ⟨g,s⟩,l⟩

theorem positive (g : Group a) : 0 < width a ok g := by
  let i := rep a g
  let s := WhirTableSlots.own a ok i
  exact ((ok.sizes (owner a ok ⟨g,s⟩)).1).trans_le
    (single_le_sum (f := height a ok g) (fun _ _ => Nat.zero_le _) (mem_univ s))

def layout : Layout (∑ i, a.rows i) where
  groups := (WhirTableSlots.order a).length
  width := width a ok
  root g := (a.desc (rep a g)).tree
  positive := positive a ok
  index := permutation a ok

theorem owner_tree (s : Slot a) :
    (a.desc (owner a ok s)).tree = (layout a ok).root s.1 :=
  WhirTableSlots.same_tree a (member a ok (rep a s.1) s.2).1

end Directory

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
