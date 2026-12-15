module
public import FormalProof4FHE.HasteBoots.WhirHonestGenerated

@[expose] public section
/-! Check aliasing on route destinations before sampling any challenges. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestRoutes
open WhirHonestPayload
open WhirStageWire (Shape Book)
open WhirGoldFour (K)
open WhirOtp (Memory)
noncomputable section

variable {sh : Shape} {p r t : ℕ} (bk : Book sh p r t) (s : Source bk)

structure Compatible : Prop where
  present : ∀ (j : Fin (t+1)) (i i' : Fin r) x y,
    (bk.parts j).route i = .inl x → (bk.parts j).route i' = .inl y →
    x.table = y.table → x.row = y.row → s.v i = s.v i' ∧ x.off = y.off
  missing : ∀ (j j' : Fin (t+1)) (i i' : Fin r) x y,
    (bk.parts j).route i = .inr x → (bk.parts j').route i' = .inr y →
    x.vector = y.vector → x.row.val = y.row.val →
    j = j' ∧ s.v i = s.v i' ∧ x.off = y.off

variable (a : Memory) (gamma : K)

theorem lanes (h : Compatible bk s) : (base bk s a).FactorsThrough (position bk) := by
  rintro ⟨j,i,x,hx,q,k⟩ ⟨j',i',y,hy,q',k'⟩ eq
  have same : j = j' := Fin.ext (congrArg Prod.fst eq)
  subst j'
  have upper := congrArg s.upper eq
  simp only [position,Prod.mk.injEq] at eq
  obtain ⟨_,table,query,cell⟩ := eq
  have div := congrArg (fun n => n / (4+p)) cell
  have pos : 0 < 4+p := by omega
  simp only [Nat.mul_comm _ (4+p),Nat.mul_add_div pos,Nat.div_eq_of_lt k.isLt,
    Nat.div_eq_of_lt k'.isLt,Nat.add_zero] at div
  have lane : k = k' := by
    rw [div] at cell
    exact Fin.ext (Nat.add_left_cancel cell)
  have qeq : q = q' := Fin.ext query
  subst q' k'
  obtain ⟨v,off⟩ := h.present j i i' x y hx hy (Fin.ext table) div
  unfold base
  rw [upper]
  dsimp only [WhirHonestLanes.cell]
  rw [v,off,div]

theorem gaps (h : Compatible bk s) : (ext bk s a gamma).FactorsThrough (pair bk) := by
  rintro ⟨j,i,x,hx⟩ ⟨j',i',y,hy⟩ eq
  have flags := congrArg s.flags eq
  obtain ⟨same,v,off⟩ := h.missing j j' i i' x y hx hy
    (Fin.ext (congrArg Prod.fst eq)) (congrArg Prod.snd eq)
  subst j'
  unfold ext
  rw [flags]
  dsimp only [WhirHonestLanes.crossWord]
  rw [v,off]

theorem consistent (h : Compatible bk s) : Consistent bk s a gamma :=
  ⟨lanes bk s a h,gaps bk s a gamma h⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestRoutes
