import FormalProof4FHE.LWE.GSWOneCircularNativePathSteps

/-! # Low gadget levels, an independent binary string and a linear hint -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativePad
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow observe blank)
open Extrapolate (score)

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "pub" => publicSamples k
local notation "Q" => ZMod (modulus k)
local notation "q" => modulus k
local notation "Wg" => TFHE.Gadget.Base.Parameters.levels (native k)
local notation "b" => GSWOneCircular.weight k
local notation "col" => publicColumn (native k) (n := N) (p := pub)
local notation "coord" => Fin (N+1)
local notation "lvl" => Fin Wg
local notation "desc" => Fin N × (Fin (N+1) × Fin Wg)

/-- A single small-modulus hash output per secret bit. -/
def base := 2^(2 * scale k)
instance : NeZero (base k) := ⟨by unfold base; positivity⟩

/-- The bottom levels accommodate a longer auxiliary binary string. -/
def depth := min Wg (3 * scale k)
def length := N * depth k

local notation "D" => base k
local notation "a" => depth k
local notation "m" => length k
local notation "shape" => Fin N → Fin Wg → Q

theorem factor (hk : 1 ≤ k) : b * D = q := by
  unfold GSWOneCircular.weight base modulus
  rw [← pow_add,Nat.sub_add_cancel (by unfold scale; nlinarith)]

theorem lower (hk : 4 ≤ k) : a = 3 * scale k := by
  exact min_eq_right (show 3 * (k+1) ≤ (k+1)^2 by nlinarith)

theorem big (hk : 4 ≤ k) : D ≤ b ∧ 2^a ≤ b := by
  rw [lower k hk]
  unfold GSWOneCircular.weight base scale
  constructor <;> apply Nat.pow_le_pow_right (by decide) <;> nlinarith [Nat.sub_add_cancel
    (show 2 * (k+1) ≤ (k+1)^2 by nlinarith)]

theorem capacity (hk : 4 ≤ k) : (2*scale k)*N + 2*k ≤ m := by
  rw [length,lower k hk]
  have hn : 2 ≤ N := by
    rw [dim_formula]
    exact Nat.le_mul_of_pos_right _ (by positivity)
  unfold scale
  nlinarith

/-- Decode the existing public/control column ordering. -/
def field (c : Fin M) : Option (desc) :=
  Fin.addCases (fun _ : Fin pub ↦ none) (fun u ↦ some (selfKeyPosition N Wg u)) c

theorem field_public (i : Fin pub) : field k (col i) = none := by
  simp [field,publicColumn,count,errorCount]

theorem field_level (i : Fin N) (j : coord) (l : lvl) :
    field k (levelRow k (i,j) l) = some (i,j,l) := by
  simp [field,levelRow,count,errorCount,selfKeyPosition_selfKeyColumn]

theorem columns {P : Fin M → Prop}
    (hp : ∀ i, P (col i)) (hg : ∀ i j l, P (levelRow k (i,j) l)) (c : Fin M) : P c := by
  unfold count errorCount at c
  refine Fin.addCases (fun u ↦ hp u) (fun z ↦ ?_) c
  let x := selfKeyPosition N Wg z
  have he : selfKeyColumn x.1 x.2.1 x.2.2 = z := by
    simp only [x,selfKeyColumn,selfKeyPosition,Prod.mk.eta,Equiv.apply_symm_apply]
  simpa only [levelRow,he] using hg x.1 x.2.1 x.2.2

def helper (j : coord) (r : Fin m) : Fin M :=
  let u : Fin N × Fin a := finProdFinEquiv.symm r
  levelRow k (u.1,j) (u.2.castLE (min_le_left _ _))

def low (c : Fin M) : Bool := match field k c with
  | none => false
  | some (_,_,l) => decide (l.val < a)

theorem low_helper (j : coord) (r : Fin m) : low k (helper k j r) = true := by
  simp only [helper,low,field_level,decide_eq_true_eq]
  exact (finProdFinEquiv.symm r : Fin N × Fin a).2.isLt

/-- Put the same value in the gadget slot at all coordinates in a level. -/
def mark (f : shape) (j : Option (Fin N)) (c : Fin M) : Q :=
  match field k c with
  | none => 0
  | some (i,v,l) => if Fin.cases none some v = j then f i l else 0

def markBatch (f : shape) : Obs := (Matrix.of (fun i ↦ mark k f (some i)),mark k f none)

def message (s : Ks) : shape := fun i l ↦ binaryEmbed s i * (2:Q)^l.val

theorem mark_stamp (s : Ks) : markBatch k (message k s) = stamp (native k) pub s := by
  apply Prod.ext
  · ext i c
    apply columns k (P := fun u ↦ (markBatch k (message k s)).1 i u =
      (stamp (native k) pub s).1 i u) _ _ c
    · intro j
      simp only [markBatch,of_apply,mark,field_public,stamp,maskShift]
      simp [publicColumn,jointMessages,errorCount]
    intro r j l
    change mark k (message k s) (some i) (levelRow k (r,j) l) = _
    simp only [mark,field_level,stamp,maskShift]
    simp only [levelRow,jointLayout,jointMessages,errorCount,Fin.addCases_right,
      selfKeyMessages,selfKeyLayout,selfKeyPosition_selfKeyColumn,message]
    rfl
  funext c
  apply columns k (P := fun u ↦ (markBatch k (message k s)).2 u =
    (stamp (native k) pub s).2 u) _ _ c
  · intro j
    simp only [markBatch,mark,field_public,stamp,bodyShift]
    simp [publicColumn,jointMessages,errorCount]
  intro r j l
  simp only [markBatch,mark,field_level,stamp,bodyShift]
  simp only [levelRow,jointLayout,jointMessages,errorCount,Fin.addCases_right,
    selfKeyMessages,selfKeyLayout,selfKeyPosition_selfKeyColumn,message]
  rfl

end

/-! ## The linear hint cancels the auxiliary gadget values -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Q" => ZMod (modulus k)
local notation "Wg" => TFHE.Gadget.Base.Parameters.levels (native k)
local notation "b" => GSWOneCircular.weight k
local notation "coord" => Fin (N+1)
local notation "lvl" => Fin Wg
local notation "D" => base k
local notation "R" => ZMod (base k)
local notation "a" => depth k
local notation "m" => length k
local notation "Kp" => Bits (length k)
local notation "Vec" => Fin (dimension k) → ZMod (base k)
local notation "Cmat" => Fin (length k) → Fin (dimension k) → ZMod (base k)
local notation "shape" => Fin N → Fin Wg → Q

open LeftoverHash (binarySubsetSum)
local instance : NeZero (GSWOneCircular.weight k) := ⟨by unfold GSWOneCircular.weight; positivity⟩

/-- One linear hint on the two binary strings, over a smaller ring. -/
def hint (C : Cmat) (t : Kp) (s : Ks) : Vec := binarySubsetSum C t + binaryEmbed s

def lift (x : R) : Q := ↑(b*x.val)

theorem lift_eq (hk : 1 ≤ k) (x : R) :
    lift k x = HelperEntropy.high (factor k hk).symm x := rfl

theorem lift_nat (hk : 1 ≤ k) (x : ℕ) : lift k (x:R) = (b:Q) * x := by
  rw [lift,ZMod.val_natCast,← Nat.mul_mod_mul_left,factor k hk,ZMod.natCast_mod,
    ← factor k hk,Nat.cast_mul]

theorem annihilate (hk : 1 ≤ k) (x : R) : (D:Q) * lift k x = 0 := by
  rw [lift,Nat.cast_mul,← mul_assoc,mul_comm (D:Q),← Nat.cast_mul,factor k hk,
    ZMod.natCast_self,zero_mul]

def atLevel (l : lvl) : ℕ := 2^l.val / b

def coeff (C : Cmat) (i : Fin N) (l : lvl) (r : Fin m) : ℕ :=
  ((atLevel k l:R) * C r i).val

def masked (t : Kp) : shape := fun i l ↦
  if hl : l.val < a then lift k (binaryEmbed t (finProdFinEquiv (i,(⟨l.val,hl⟩ : Fin a)))) else 0

def disclosed (h : Vec) : shape := fun i l ↦
  if l.val < a then 0 else lift k ((atLevel k l:R) * h i)

theorem masked_helper (t : Kp) (r : Fin m) (j : coord) (u : Option (Fin N)) :
    mark k (masked k t) u (helper k j r) =
      if Fin.cases none some j = u then lift k (binaryEmbed t r) else 0 := by
  let v : Fin N × Fin a := finProdFinEquiv.symm r
  change mark k (masked k t) u (levelRow k (v.1,j) (v.2.castLE (min_le_left _ _))) = _
  simp only [mark,field_level]
  have hh : (v.2.castLE (show a ≤ Wg from min_le_left _ _)).val < a := v.2.isLt
  have hx : masked k t v.1 (v.2.castLE (min_le_left _ _)) = lift k (binaryEmbed t r) := by
    unfold masked
    split
    · change lift k (binaryEmbed t (finProdFinEquiv v)) = _
      rw [show finProdFinEquiv v = r from Equiv.apply_symm_apply _ _]
    · contradiction
  rw [hx]

theorem product (hk : 1 ≤ k) (x : R) (e : Bool) :
    lift k (x * (if e then (1:R) else 0)) =
      (x.val:Q) * lift k (if e then 1 else 0) := by
  cases e
  · simp [lift]
  simp only [ite_true,mul_one]
  have hu : lift k 1 = (b:Q) := by simpa using lift_nat k hk 1
  rw [hu,lift,Nat.cast_mul,mul_comm]

theorem cancel (hk : 1 ≤ k) (C : Cmat) (t : Kp) (s : Ks) (i : Fin N) (l : lvl) :
    lift k ((atLevel k l:R) * hint k C t s i) =
      (∑ r, (coeff k C i l r:Q) * lift k (binaryEmbed t r)) +
      lift k ((atLevel k l:R) * binaryEmbed s i) := by
  simp only [hint,Pi.add_apply,binarySubsetSum,Finset.sum_apply,mul_add,Finset.mul_sum,
    lift_eq k hk,map_add,map_sum]
  refine congrArg (· + _) (Finset.sum_congr rfl fun r _ ↦ ?_)
  have he : (if t r then C r else (0:Vec)) i =
      C r i * (if t r then 1 else 0) := by cases t r <;> simp
  rw [he,← mul_assoc]
  exact product k hk _ (t r)

end

end FormalProof4FHE.LWE.GSWOneCircular.NativePad
