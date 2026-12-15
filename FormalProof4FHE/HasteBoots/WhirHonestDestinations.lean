module
public import FormalProof4FHE.HasteBoots.WhirHonestRegisteredWriter

@[expose] public section
/-! A finite check for route compatibility independent of the source.
The first coordinate separates global cross vectors from stage tables. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestDestinations
open WhirStageWire (Shape Book)
open WhirHonestPayload (Source)
open WhirHonestRoutes (Compatible)
open NativeFields (Goldilocks)

variable {sh : Shape} {p r t : ℕ} (bk : Book sh p r t)

def key (j : Fin (t+1)) (i : Fin r) : ℕ × ℕ × ℕ :=
  ((bk.parts j).route i).elim
    (fun x => (j.val+1,x.table.val,x.row))
    (fun x => (0,x.vector.val,x.row.val))

def Unique := ∀ j i k h, key bk j i = key bk k h → j = k ∧ i = h

def check : Bool :=
  decide (∀ j i k h, key bk j i = key bk k h → j = k ∧ i = h)

theorem checked : check bk = true ↔ Unique bk := by
  unfold check Unique
  exact decide_eq_true_iff

theorem compatible (ok : Unique bk) (s : Source bk) : Compatible bk s := by
  constructor
  · intro j i h x y hx hy table row
    have eq : key bk j i = key bk j h := by simp [key,hx,hy,table,row]
    obtain ⟨_,rfl⟩ := ok _ _ _ _ eq
    cases Sum.inl.inj (hx.symm.trans hy)
    exact ⟨rfl,rfl⟩
  · intro j k i h x y hx hy vector row
    have eq : key bk j i = key bk k h := by simp [key,hx,hy,vector,row]
    obtain ⟨rfl,rfl⟩ := ok _ _ _ _ eq
    cases Sum.inr.inj (hx.symm.trans hy)
    exact ⟨rfl,rfl,rfl⟩

noncomputable section

def distinct (i : Fin r) (n : ℕ) : Goldilocks := if n = i.val then 1 else 0

theorem separate : Function.Injective (distinct (r := r)) := by
  intro i h eq
  by_contra ne
  have diff : i.val ≠ h.val := fun same => ne (Fin.ext same)
  have at_i := congrFun eq i.val
  simp [distinct,diff] at at_i

theorem necessary (s : Source bk) (ok : Compatible bk {s with v := distinct}) : Unique bk := by
  intro j i k h eq
  unfold key at eq
  cases hx : (bk.parts j).route i with
  | inl x =>
    cases hy : (bk.parts k).route h with
    | inl y =>
      simp only [hx,hy,Sum.elim_inl,Prod.mk.injEq,Nat.succ.injEq] at eq
      obtain ⟨same,table,row⟩ := eq
      have jk : j = k := Fin.ext (by omega)
      subst k
      exact ⟨rfl,separate (ok.present j i h x y hx hy (Fin.ext table) row).1⟩
    | inr y => simp [hx,hy] at eq
  | inr x =>
    cases hy : (bk.parts k).route h with
    | inl y => simp [hx,hy] at eq
    | inr y =>
      simp [hx,hy] at eq
      obtain ⟨same,val,_⟩ := ok.missing j k i h x y hx hy (Fin.ext eq.1) eq.2
      exact ⟨same,separate val⟩

theorem criterion (s : Source bk) :
    check bk = true ↔ ∀ u : Source bk, Compatible bk u :=
  (checked bk).trans ⟨compatible bk,fun ok => necessary bk s (ok _)⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestDestinations
