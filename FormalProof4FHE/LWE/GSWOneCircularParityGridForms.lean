import FormalProof4FHE.LWE.GSWOneCircularNativeCarrySecurity
import FormalProof4FHE.LWE.GSWOneCircularPrecisionGatesDegree

/-! # Affine representation of double products on a translated parity grid -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.ParityGrid
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)
open NativeXor (Fits val)
open NativeBalance (sign sign_sq sign_xor walk)
open NativeShort (ratio)
open Parity (combine flipBy)

/-! ## Affine interpolation of parity over rings killed by a power of two -/

section

variable {n d r : ℕ} {R : Type} [CommRing R]
local notation "Key" => Bits n

variable {α : Type}

def parity (w : List α) (f : α → Bool) : Bool := w.foldr (fun i b ↦ f i ^^ b) false

theorem cons (a : α) (w : List α) (f : α → Bool) :
    parity (a::w) f = (f a ^^ parity w f) := rfl

theorem append (u w : List α) (f : α → Bool) :
    parity (u ++ w) f = (parity u f ^^ parity w f) := by
  induction u with
  | nil => simp [parity]
  | cons a u ih => rw [List.cons_append,cons,cons,ih,Bool.xor_assoc]

theorem xor (x y : Bool) :
    (val (x ^^ y) : R) = val x + val y - 2*val x*val y := by
  cases x <;> cases y <;> simp [val]
  ring

theorem delta (x y : Bool) (a b : R) :
    (a + b * val (x ^^ y)) - (a + b * val y) =
      b * val x + (-2 * b * val x) * val y := by
  rw [xor]
  ring

/-- Every difference in one argument multiplies the coefficient of
the remaining parity by −2 times a bit. -/
theorem extend (P : Key → Prop) (f : Key → α → Bool)
    (t : ℕ) (a b : Key → R) (hz : ∀ s, 2^t * b s = 0)
    (h : ∀ w : List α, w.length ≤ t →
      Fits P (fun s ↦ a s + b s * val (parity w (f s)))) (w : List α) :
    Fits P (fun s ↦ a s + b s * val (parity w (f s))) := by
  induction t generalizing a b w with
  | zero =>
    simp only [pow_zero,one_mul] at hz
    simpa only [hz,zero_mul] using h [] (by simp)
  | succ t ih =>
    induction w with
    | nil => exact h [] (by simp)
    | cons i w hw =>
      have he := ih (fun s ↦ b s * val (f s i)) (fun s ↦ -2 * b s * val (f s i))
      have hb : ∀ s, 2^t * (-2 * b s * val (f s i)) = 0 := by
        intro s
        rw [show (2:R)^t * (-2 * b s * val (f s i)) =
          -(2^(t+1) * b s) * val (f s i) by ring,hz,neg_zero,zero_mul]
      have hl (u : List α) (hu : u.length ≤ t) :
          Fits P (fun s ↦ b s * val (f s i) + (-2 * b s * val (f s i)) * val (parity u (f s))) := by
        refine ((h (i::u) (by simpa using hu)).sub (h u (by omega))).congr ?_
        intro s _
        rw [cons,delta]
      refine (hw.add (he hb hl w)).congr ?_
      intro s _
      rw [cons,← delta]
      abel

theorem complete (P : Key → Prop) (f : Key → α → Bool) (t : ℕ) (hz : (2:R)^t = 0)
    (h : ∀ w : List α, w.length ≤ t → Fits P (fun s ↦ (val (parity w (f s)) : R)))
    (w : List α) : Fits P (fun s ↦ (val (parity w (f s)) : R)) := by
  simpa only [one_mul,zero_add] using extend P f t (fun _ ↦ (0:R)) (fun _ ↦ 1)
    (by simp [hz]) (fun u hu ↦ by simpa using h u hu) w

end

/-! ## An array of parity coordinates and a uniform shift -/

section

variable {n d r : ℕ} {R : Type} [CommRing R]
local notation "Point" => Option (Fin d)
local notation "Slot" => Fin r → Option (Fin d)
local notation "Seed" => Bits d
local notation "Key" => Bits n

abbrev Layout (n d r : ℕ) := (Fin r → Option (Fin d)) ↪ Fin n

def get (x : Seed) (i : Point) := i.elim false x

theorem padded (w : List (Point)) (h : w.length ≤ r) :
    ∃ p : Slot, ∀ x : Seed, parity (List.ofFn p) (get x) = parity w (get x) := by
  induction r generalizing w with
  | zero =>
    have he : w = [] := List.eq_nil_of_length_eq_zero (by omega)
    exact ⟨fun _ ↦ none, by simp [he]⟩
  | succ r ih =>
    cases w with
    | nil =>
      obtain ⟨p,hp⟩ := ih [] (by simp)
      refine ⟨Fin.cons none p,?_⟩
      intro x
      simp [List.ofFn_succ,cons,hp,get]
    | cons i w =>
      obtain ⟨p,hp⟩ := ih w (by simpa using h)
      refine ⟨Fin.cons i p,?_⟩
      intro x
      simp [List.ofFn_succ,cons,hp]

variable (ι : Layout n d r)

noncomputable def code (x : Seed) : Key :=
  Function.extend ι (fun p ↦ parity (List.ofFn p) (get x)) (fun _ ↦ false)

theorem at_slot (x : Seed) (p : Slot) :
    code ι x (ι p) = parity (List.ofFn p) (get x) :=
  ι.injective.extend_apply _ _ _

theorem outside (x : Seed) (i : Fin n) (hi : i ∉ Set.range ι) :
    code ι x i = false := Function.extend_apply' _ _ _ hi

noncomputable def word (i : Fin n) : List (Point) :=
  if h : i ∈ Set.range ι then List.ofFn h.choose else []

theorem entry (x : Seed) (i : Fin n) : code ι x i = parity (word ι i) (get x) := by
  unfold word
  split
  · rename_i hi
    exact (congrArg (code ι x) hi.choose_spec.symm).trans (at_slot ι x hi.choose)
  · exact outside ι x i (by assumption)

noncomputable def encode (l : Key) (x : Seed) := combine (code ι x) l

def belongs (l s : Key) := ∃ x, encode ι l x = s

noncomputable def seed (l s : Key) :=
  if h : belongs ι l s then h.choose else fun _ : Fin d ↦ false

theorem decode (l s : Key) (h : belongs ι l s) : encode ι l (seed ι l s) = s := by
  rw [seed,dite_eq_left h]
  exact h.choose_spec

end

/-! ## A common affine model for every pair of positions -/

section

variable {n d r : ℕ} {R : Type} [CommRing R]
local notation "Point" => Option (Fin d)
local notation "Key" => Bits n

variable (ι : Layout n d r) (l : Bits n)

theorem code_eq (s : Key) (h : belongs ι l s) (i : Fin n) :
    code ι (seed ι l s) i = (s i ^^ l i) := by
  have hh := congrFun (decode ι l s h) i
  change (code ι (seed ι l s) i ^^ l i) = s i at hh
  rw [← hh]
  simp

theorem fits_padded (w : List (Point)) (hw : w.length ≤ r) :
    Fits (belongs ι l) (fun s ↦ (val (parity w (get (seed ι l s))) : R)) := by
  obtain ⟨p,hp⟩ := padded w hw
  refine ((NativeXor.bit (R := R) (ι p)).flip (l (ι p))).congr ?_
  intro s hs
  rw [← code_eq ι l s hs,at_slot,hp]

theorem fits_xor (hz : (2:R)^r = 0) (i j : Fin n) :
    Fits (belongs ι l) (fun s ↦ (val (s i ^^ s j) : R)) := by
  have h := complete (belongs ι l) (fun s ↦ get (seed ι l s)) r hz (fits_padded ι l)
    (word ι i ++ word ι j)
  refine (h.flip (l i ^^ l j)).congr ?_
  intro s hs
  simp only [append,← entry,code_eq ι l s hs]
  cases s i <;> cases s j <;> cases l i <;> cases l j <;> rfl

/-- The double product fits an affine form even for distinct coordinates. -/
theorem product (hz : (2:R)^r = 0) (i j : Fin n) :
    Fits (belongs ι l) (fun s ↦ 2 * ((val (s i) : R) * val (s j))) := by
  refine (((NativeXor.bit i).add (NativeXor.bit j)).sub (fits_xor ι l hz i j)).congr ?_
  intro s _
  rw [xor]
  ring

end

end FormalProof4FHE.LWE.GSWOneCircular.ParityGrid
