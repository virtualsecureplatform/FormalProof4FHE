import FormalProof4FHE.LWE.GSWOneCircularSharedAdderCircuit
import FormalProof4FHE.LWE.GSWOneCircularShiftWordsCircuit
import FormalProof4FHE.LWE.GSWOneCircularRecycle

/-! # Shared subset sums for random linear combinations of LWE samples -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.SubsetBank
open scoped FormalProof4FHE
open Finset
open GSWSelfKey Prediction
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open ShiftWords (gather)

section

variable {X : Type} {S : Signals X} {q w r l p m : ℕ}
local notation "R" => ZMod q
variable {d a : ℕ}
local notation "Table" t:arg => BatchTranscript (ZMod q) d t
local notation "Pin" t:arg => batch q d t w

/-! ## Reusing all subset sums within a block of inputs -/

def select (f : Fin r → X → R) (a : Bits r) (x : X) : R :=
  ∑ i, if a i then f i x else 0

def bank (w : ℕ) (f : Fin r → X → R) : Signals X := ⋃ a, wires w (select f a)

/-- Compute each partial sum once. Appending a bit only requires
one new addition for each old subset. -/
theorem build (hq : q = 2^w) (f : Fin r → X → R) (hf : ∀ i, Has S w (f i) 0) :
    Builds S (bank w f) (2^r*(5*w)) := by
  induction r with
  | zero =>
    have h := (constant (S := S) (w := w) (0:R)).series
      (U := bank w f) (.wires (by
        intro t ht
        obtain ⟨a,ha⟩ := Set.mem_iUnion.mp ht
        have eq : select f a = fun _ ↦ 0 := by funext x; simp [select]
        rwa [eq] at ha))
    exact h.budget (Nat.zero_le _)
  | succ r ih =>
    let g (i : Fin r) := f i.succ
    let U := bank w g ∪ wires w (f 0)
    have hd : Builds S U (2^r*(5*w)) :=
      (ih g (fun i ↦ hf i.succ)).parallel (hf 0)
    let B (a : Bits r) := wires w (fun x ↦ f 0 x + select g a x)
    have he (a : Bits r) : Builds U (B a) (5*w) := by
      rw [← zero_add (5*w)]
      exact SharedAdder.plus (S := U) (f := f 0) (g := select g a) hq (.wires Set.subset_union_right)
          (.wires (fun _ h ↦ Or.inl (Set.mem_iUnion.mpr ⟨a,h⟩)))
    have hh : Builds U (⋃ a, B a) (2^r*(5*w)) := by
      simpa [Bits] using gather B (fun _ ↦ 5*w) he
    have h := hd.series ((Builds.wires (show U ⊆ U from Set.Subset.rfl)).parallel hh)
    rw [zero_add] at h
    refine (h.series (.wires ?_)).budget (by rw [pow_succ,mul_two,add_mul];omega)
    intro u hu
    obtain ⟨a,ha⟩ := Set.mem_iUnion.mp hu
    let b := fun i : Fin r ↦ a i.succ
    cases h0 : a 0
    · refine Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨b,?_⟩))
      have eq : select f a = select g b := by
        funext x
        simp only [select,Fin.sum_univ_succ,h0,Bool.false_eq_true,↓reduceIte,zero_add]
        rfl
      rwa [← eq]
    · refine Or.inr (Set.mem_iUnion.mpr ⟨b,?_⟩)
      have eq : select f a = fun x ↦ f 0 x + select g b x := by
        funext x
        simp only [select,Fin.sum_univ_succ,h0,↓reduceIte]
        rfl
      rwa [eq] at ha

/-! ## One row of all the subsampled columns -/

def rowCost (p l m w : ℕ) := (p*2^l + m*(p+1)) * (5*w)

/-- Divide p*l sources into p groups. The shared work per row is
p tables of 2^l subset sums. Each output uses only p lookups and
p+1 charged additions including the fixed offset. -/
theorem row (hq : q = 2^w) (f : Fin (p*l) → X → R) (hf : ∀ i, Has S w (f i) 0)
    (c : Fin m → Bits (p*l)) (y : Fin m → R) :
    Builds S (⋃ j, wires w (fun x ↦ select f (c j) x + y j)) (rowCost p l m w) := by
  let e : Fin p × Fin l ≃ Fin (p*l) := finProdFinEquiv
  let g (i : Fin p) (k : Fin l) := f (e (i,k))
  let a (j : Fin m) (i : Fin p) (k : Fin l) := c j (e (i,k))
  let U := ⋃ i, bank w (g i)
  have hu : Builds S U (p*(2^l*(5*w))) := by
    simpa only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] using
      gather (fun i ↦ bank w (g i)) (fun _ ↦ 2^l*(5*w))
        (fun i ↦ build hq (g i) (fun k ↦ hf _))
  have he (j : Fin m) (x : X) :
      select f (c j) x = ∑ i, select (g i) (a j i) x := by
    unfold select
    rw [← Equiv.sum_comp e,Fintype.sum_prod_type]
  have hc (j : Fin m) : Has U w (fun x ↦ select f (c j) x + y j) ((p+1)*(5*w)) := by
    have h (i : Fin p) : Has U w (select (g i) (a j i)) 0 :=
      .wires (fun _ h ↦ Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨a j i,h⟩⟩)
    simp only [he]
    refine (SharedAdder.plus hq (SharedAdder.sum hq _ h univ) (constant (y j))).budget ?_
    rw [card_univ,Fintype.card_fin]
    exact le_of_eq (by ring)
  have hg := gather _ (fun _ ↦ (p+1)*(5*w)) hc
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at hg
  exact (hu.series hg).budget (by unfold rowCost; exact le_of_eq (by ring))

/-! ## Wiring mixtures of the full mask and response table -/

theorem rows (F : X → Table m)
    (h : ∀ i, Builds S (⋃ j, wires w (fun x ↦ (F x).1 i j)) a)
    (g : Builds S (⋃ j, wires w (fun x ↦ (F x).2 j)) a) :
    Builds S (pull F (Pin m)) ((d+1)*a) := by
  let U : Option (Fin d) → Signals X
    | none => ⋃ j, wires w (fun x ↦ (F x).2 j)
    | some i => ⋃ j, wires w (fun x ↦ (F x).1 i j)
  have hu : Builds S (⋃ i, U i) ((d+1)*a) := by
    have he (i : Option (Fin d)) : Builds S (U i) a := by
      cases i with
      | none => exact g
      | some j => exact h j
    simpa only [sum_const,card_univ,Fintype.card_option,Fintype.card_fin,smul_eq_mul] using
      gather U (fun _ ↦ a) he
  refine hu.series (.wires ?_)
  rintro _ ⟨_,⟨⟨i,j,b⟩,rfl⟩,rfl⟩
  refine Set.mem_iUnion.mpr ⟨i,?_⟩
  cases i <;> exact Set.mem_iUnion.mpr ⟨j,⟨b,rfl⟩⟩

def shift (y : Fin m → R) (X : Table m) : Table m := (X.1,X.2+y)

theorem shift_circuit (hq : q = 2^w) (y : Fin m → R) :
    Builds (Pin m) (pull (shift (d := d) y) (Pin m)) ((d+1)*(m*(5*w))) := by
  apply rows
  · intro i
    apply Builds.budget (m := 0) _ (Nat.zero_le _)
    apply Builds.wires
    intro _ h
    obtain ⟨j,⟨t,rfl⟩⟩ := Set.mem_iUnion.mp h
    exact ⟨(some i,j,t),rfl⟩
  have he (j : Fin m) : Has (Pin m) w (fun X ↦ (shift y X).2 j) (5*w) := by
    rw [← zero_add (5*w)]
    exact SharedAdder.plus hq (input.body j) (constant (y j))
  simpa only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] using
    gather _ (fun _ ↦ 5*w) he

def mixed (c : Fin m → Bits r) (y : Fin m → R) (X : Table r) : Table m :=
  shift y (Recycle.recycle X c)

theorem circuit (hq : q = 2^w) (c : Fin m → Bits (p*l)) (y : Fin m → R) :
    Builds (Pin (p*l)) (pull (mixed (d := d) c y) (Pin m)) ((d+1)*rowCost p l m w) := by
  apply rows
  · intro i
    have he (j : Fin m) :
        (fun X : Table (p*l) ↦ (mixed c y X).1 i j) =
        (fun X ↦ select (fun k Z ↦ Z.1 i k) (c j) X + (0:R)) := by
      funext X
      rw [add_zero]
      change (∑ k, if c j k then (fun i ↦ X.1 i k) else 0) i = _
      rw [Finset.sum_apply]
      unfold select
      apply Finset.sum_congr rfl
      intro k _
      cases c j k <;> rfl
    simp only [he]
    exact row hq (fun k (X : Table (p*l)) ↦ X.1 i k) (fun k ↦ input.mask i k) c (fun _ ↦ 0)
  exact row hq (fun k (X : Table (p*l)) ↦ X.2 k) (fun k ↦ input.body k) c y

/-! ## A common per-column price for both paths -/

/-- For at least p*l output columns, amortize the shared tables
over the output columns. The smaller tables only need a shift. -/
def charge (d p l w : ℕ) := (d+1)*(p+1+(2^l/l+1))*(5*w)

theorem amortize (hl : 0 < l) (hm : p*l ≤ m) :
    (d+1)*rowCost p l m w ≤ m*charge d p l w := by
  have e : 2^l ≤ l*(2^l/l+1) := by
    have ht := Nat.div_add_mod (2^l) l
    have hr := Nat.mod_lt (2^l) hl
    rw [Nat.mul_add,mul_one]
    omega
  have h : p*2^l ≤ m*(2^l/l+1) := by
    refine (Nat.mul_le_mul_left p e).trans ?_
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ hm
  unfold rowCost charge
  calc
    _ ≤ (d+1)*((m*(2^l/l+1) + m*(p+1)) * (5*w)) := by gcongr
    _ = _ := by ring

theorem direct : (d+1)*(m*(5*w)) ≤ m*charge d p l w := by
  unfold charge
  calc
    _ = m*((d+1)*1*(5*w)) := by ring
    _ ≤ _ := by gcongr; exact Nat.succ_le_succ (Nat.zero_le _)

end

end FormalProof4FHE.LWE.GSWOneCircular.SubsetBank
