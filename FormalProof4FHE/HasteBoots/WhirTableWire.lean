module
public import FormalProof4FHE.HasteBoots.WhirTableProof

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirTableWire
open NativeRootMessage (Digest)
open WhirTableSlots (Tables Valid order)
open WhirLiftCache (Groups Block)
open WhirMultiProof (Quartic Cache)
open WhirMainColumns (Columns)
open WhirMainOpenings (Final)
open WhirProofLoop (Stage)
open WhirProofRounds (Opening)
open WhirStageReader (Spec planAt)
noncomputable section

structure Layout (n r : ℕ) where
  tables : Tables n
  cap : ℕ
  valid : Valid tables cap
  total : (∑ i, tables.rows i) = r

variable {n r p : ℕ} (a : Layout n r)

def parse (tables : Tables n) (cap r : ℕ) : Option (Layout n r) := by
  classical
  exact if h : Valid tables cap ∧ (∑ i, tables.rows i) = r then some ⟨tables,cap,h.1,h.2⟩ else none

theorem parsed (tables : Tables n) (cap r : ℕ) :
    (parse tables cap r).isSome = true ↔ Valid tables cap ∧ (∑ i, tables.rows i) = r := by
  unfold parse
  split <;> simp_all

def layout : Groups n r where
  group := WhirTableRows.group a.tables a.valid
  row i := (WhirTableRows.groups a.tables a.valid).row (i.cast a.total.symm)

structure Payload (m : Tables n) where
  opened : ∀ i, ℕ → Block (m.rows i) 1
  paths : Fin (order m).length → List Digest
  mask : ℕ → Block 4 1
  aux : List Digest
  otp : Quartic
  tail : Fin 228 → Quartic
  first : Stage 1
  tree : Digest
  values : Fin 212 → Quartic
  quot : Fin 227 → Quartic
  second : Stage 4
  op1 : Opening 4
  third : Stage 4
  op2 : Opening 4
  polys : Fin 3 → WhirPublicRounds.Poly
  proof : Final

variable (d : Payload a.tables)

def wire : WhirMainWire.Wire (layout a) :=
  ⟨d.otp,d.tail,d.first,
    ⟨WhirTableRows.concatenate a.tables a.valid d.opened,a.tables.desc,
      WhirTableProof.path a.tables d.paths,d.mask,d.aux⟩,
    d.tree,d.values,d.quot,d.second,d.op1,d.third,d.op2,d.polys,d.proof⟩

theorem check_iff (old : Cache) (xs : InputIndexedOracle.Input) :
    WhirMainColumns.Checked (layout a) (wire a d).columns old a.tables.ctx d.tree xs ↔
      WhirTableProof.Accepted a.tables a.valid d.opened d.paths d.mask d.aux old d.tree xs :=
  (WhirTableProof.exact_check a.tables a.valid d.opened d.paths d.mask d.aux old d.tree xs).symm

theorem row_limit (s : Spec p r) (pr : Digest) (fits : (planAt s pr).Fits) : r ≤ 2^48 := by
  have width := (s.book.parts s.j).width
  have positive : 0 < (s.book.parts s.j).degree := by
    apply Nat.pos_of_ne_zero
    intro zero
    rw [zero,zero_add] at width
    have dvd : 4+p ∣ 1 := by rw [← width]; exact Nat.dvd_mul_left _ _
    have small := Nat.le_of_dvd (by decide : 0 < 1) dvd
    omega
  apply le_trans _ fits
  apply Nat.le_mul_of_pos_right
  exact positive.trans_le (Nat.le_add_right _ _)

include a in
theorem group_limit (s : Spec p r) (pr : Digest) (fits : (planAt s pr).Fits) : n ≤ 2^64 := by
  have h := WhirTableProof.table_limit a.tables a.valid
  rw [a.total] at h
  exact h.trans ((row_limit s pr fits).trans (by decide))

end
end FormalProof4FHE.HasteBoots.WhirTableWire
