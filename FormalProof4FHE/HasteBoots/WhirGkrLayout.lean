module
public import FormalProof4FHE.HasteBoots.WhirTopCircuit

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirGkrLayout
open WhirGoldFour (K)
open WhirAuxBuilder (Cell MulRow)
open WhirStageWeights (usable)
open WhirLookupRegistration (Setup)
open WhirLookupLayout (slots length)
open WhirTopCircuit (Stage)
open WhirTopFraction (Row cells)
open WhirLookupTop (masks)
open WhirGateSteps (Msg boolean horner)
open WhirGateWire (Four)
open WhirMultiProof (extValue)
noncomputable section

structure Layer (s : Setup) (k : ℕ) where
  alpha : K
  poly : Fin k → Msg
  rho : Fin k → K
  children : Row s → Four
  mu : K

variable {s : Setup} {m n : ℕ}
abbrev Index (s : Setup) := Fin s.layers

structure Chain (s : Setup) (n m : ℕ) where
  stage : Stage s n m
  mu : K
  zk : K
  layers : (j : Index s) → Layer s (j.val+1)
  gates : stage.loc.gateBase + 5*slots s.keys + 3*(s.layers*slots s.keys) ≤ m+1
  capacity : WhirTopFraction.masks s + 20*slots s.keys + 28*(s.layers*slots s.keys) ≤ usable
  equations : stage.loc.eqBase + 3*slots s.keys + 2*s.layers ≤ stage.mult.val

variable (c : Chain s n m) (j : Index s)

def maskBase (s : Setup) (j : Index s) := s.off + length s.keys + 4 + masks j.val

theorem step (k : ℕ) : masks (k+1) = masks k + (1+3*(k+1))*4 := by
  rw [masks,masks,Finset.sum_range_succ,add_mul]

theorem maskFits (s : Setup) (j : Index s) :
    maskBase s j + (1+3*(j.val+1))*4 ≤ usable := by
  have le : masks (j.val+1) ≤ masks s.layers := by
    apply Nat.mul_le_mul_right
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono j.isLt)
      (fun _ _ _ => Nat.zero_le _)
  rw [step] at le
  have h := s.fits
  unfold WhirLookupTop.first at h
  unfold maskBase
  omega

def ordinal (i : Row s) := j.val * slots s.keys + i.val

theorem bound (i : Row s) : ordinal j i < s.layers * slots s.keys := by
  have lt := Nat.mul_le_mul_right (slots s.keys) j.isLt
  rw [Nat.succ_mul] at lt
  exact (Nat.add_lt_add_left i.isLt _).trans_le lt

def base (i : Row s) := WhirTopFraction.masks s + 20*slots s.keys + 28*ordinal j i

/-- Each inner row interleaves four received quartics with three product pads. -/
def child (i : Row s) (u : Fin 4) : Cell :=
  ⟨extValue ((c.layers j).children i u),base j i + 4*u.val,by
    have h := c.capacity
    have le := bound j i
    unfold base
    omega⟩

def product (i : Row s) (u : Fin 3) : MulRow m :=
  let xs := child c j i
  ⟨⟨c.stage.loc.gateBase + 5*slots s.keys + 3*ordinal j i + u.val,by
    have h := c.gates
    have le := bound j i
    omega⟩,![xs 0,xs 1,xs 2] u,![xs 3,xs 2,xs 3] u,base j i + 16 + 4*u.val,by
    have h := c.capacity
    have le := bound j i
    unfold base
    omega⟩

def position (b : Fin 2) : Fin n :=
  ⟨c.stage.loc.eqBase + 3*slots s.keys + 2*j.val + b.val,by
    have h := c.equations
    have le := c.stage.mult.isLt
    omega⟩

def previous : Index s → Row s → Fin 4 → Cell
  | ⟨0,_⟩, i =>
    let x := cells s c.stage.top i
    ![x.p0,x.p1,x.q0,x.q1]
  | ⟨k+1,h⟩, i => child c ⟨k,by omega⟩ i

def point : (i : Index s) → Fin (i.val+1) → K
  | ⟨0,_⟩ => fun _ => c.mu
  | ⟨k+1,h⟩ =>
    let last := c.layers ⟨k,by omega⟩
    Fin.cons last.mu last.rho

def claim : ℕ → K
  | 0 => boolean ((c.layers j).poly 0)
  | r+1 =>
    let i := Fin.ofNat (j.val+1) r
    horner ((c.layers j).poly i) ((c.layers j).rho i)

def Checks := ∀ r, boolean ((c.layers j).poly r) = claim c j r.val

theorem transition (r : Fin (j.val+1)) :
    claim c j (r.val+1) = horner ((c.layers j).poly r) ((c.layers j).rho r) := by
  rw [claim,show Fin.ofNat (j.val+1) r.val = r from Fin.ext (Nat.mod_eq_of_lt r.isLt)]

def eqValue :=
  ∏ u, let x := point c j u; let y := (c.layers j).rho u
       x*y + (1-x)*(1-y)


theorem ordered {j k : Index s} (lt : j < k) (i r : Row s) :
    ordinal j i < ordinal k r := by
  have h := Nat.mul_le_mul_right (slots s.keys) (show j.val+1 ≤ k.val from lt)
  rw [Nat.succ_mul] at h
  exact (Nat.add_lt_add_left i.isLt _).trans_le (h.trans (Nat.le_add_right _ _))

abbrev Products (s : Setup) := Index s × Row s × Fin 3
abbrev Equations (s : Setup) := Index s × Fin 2

def gateAt (x : Products s) := (product c x.1 x.2.1 x.2.2).idx
def rowAt (x : Equations s) := position c x.1 x.2

theorem indices : Function.Injective (gateAt c) := by
  rintro ⟨j,i,u⟩ ⟨k,r,v⟩ eq
  have same : c.stage.loc.gateBase + 5*slots s.keys + 3*ordinal j i + u.val =
      c.stage.loc.gateBase + 5*slots s.keys + 3*ordinal k r + v.val := congrArg Fin.val eq
  have ord : ordinal j i = ordinal k r := by omega
  have jk : j = k := le_antisymm (le_of_not_gt (fun h => (ordered h r i).ne ord.symm))
    (le_of_not_gt (fun h => (ordered h i r).ne ord))
  subst k
  have ir : i = r := Fin.ext (Nat.add_left_cancel ord)
  have uv : u = v := Fin.ext (by omega)
  rw [ir,uv]

theorem positions : Function.Injective (rowAt c) := by
  rintro ⟨j,u⟩ ⟨k,v⟩ eq
  have same : c.stage.loc.eqBase + 3*slots s.keys + 2*j.val + u.val =
      c.stage.loc.eqBase + 3*slots s.keys + 2*k.val + v.val := congrArg Fin.val eq
  exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))

theorem gateRange (x : Products s) :
    c.stage.loc.gateBase + 5*slots s.keys ≤ (gateAt c x).val ∧
    (gateAt c x).val < c.stage.loc.gateBase + 5*slots s.keys + 3*(s.layers*slots s.keys) := by
  have h := bound x.1 x.2.1
  have lt := x.2.2.isLt
  simp only [gateAt,product]
  omega

theorem rowRange (x : Equations s) :
    c.stage.loc.eqBase + 3*slots s.keys ≤ (rowAt c x).val ∧
    (rowAt c x).val < c.stage.mult.val := by
  have h := c.equations
  have le := x.1.isLt
  have lt := x.2.isLt
  simp only [rowAt,position]
  omega
end
end FormalProof4FHE.HasteBoots.WhirGkrLayout
