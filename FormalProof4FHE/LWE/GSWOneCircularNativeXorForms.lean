import FormalProof4FHE.LWE.GSWOneCircularNativeLinearGame

/-! # Affine representations of products using parity coordinates -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeXor
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)

/-! ## Affine representations on a set of binary words -/

section

variable {n b d : ℕ} {R : Type} [CommRing R]
local notation "Words" => Fin n → Bool

def Fits (P : (Words) → Prop) (f : (Words) → R) : Prop :=
  ∃ (c : Fin n → R) (r : R), ∀ s, P s → f s = binaryEmbed s ⬝ᵥ c + r

def val (x : Bool) : R := if x then 1 else 0

variable {P : (Fin n → Bool) → Prop} {f g : (Fin n → Bool) → R}

theorem bit (j : Fin n) : Fits P (fun s ↦ (val (s j) : R)) := by
  refine ⟨Pi.single j 1,0,?_⟩
  intro s _
  simp [dotProduct_single,val,binaryEmbed]

theorem constant (r : R) : Fits P (fun _ ↦ r) :=
  ⟨0,r,by intro s _; simp⟩

theorem Fits.congr (hf : Fits P f) (h : ∀ s, P s → f s = g s) : Fits P g := by
  obtain ⟨c,r,hc⟩ := hf
  exact ⟨c,r,fun s hs ↦ (h s hs).symm.trans (hc s hs)⟩

theorem Fits.add (hf : Fits P f) (hg : Fits P g) : Fits P (fun s ↦ f s + g s) := by
  obtain ⟨c,r,hc⟩ := hf
  obtain ⟨a,t,ha⟩ := hg
  exact ⟨c+a,r+t,by intro s hs; dsimp only; rw [hc s hs,ha s hs,dotProduct_add]; abel⟩

theorem Fits.sub (hf : Fits P f) (hg : Fits P g) : Fits P (fun s ↦ f s - g s) := by
  obtain ⟨c,r,hc⟩ := hf
  obtain ⟨a,t,ha⟩ := hg
  exact ⟨c-a,r-t,by intro s hs; dsimp only; rw [hc s hs,ha s hs,dotProduct_sub]; abel⟩

theorem Fits.mul (hf : Fits P f) (a : R) : Fits P (fun s ↦ a * f s) := by
  obtain ⟨c,r,hc⟩ := hf
  refine ⟨a • c,a*r,?_⟩
  intro s hs
  dsimp only
  rw [hc s hs,dotProduct_smul,smul_eq_mul,mul_add]

theorem complement (x : Bool) : (val (!x) : R) = 1 - val x := by
  cases x <;> simp [val]

theorem Fits.flip {t : (Words) → Bool} (h : Fits P (fun s ↦ (val (t s) : R))) (x : Bool) :
    Fits P (fun s ↦ (val (t s ^^ x) : R)) := by
  cases x
  · simpa using h
  refine ((constant (P := P) (1:R)).sub h).congr ?_
  intro s _
  simp [complement]

theorem Fits.product {u v : (Words) → Bool} {a : R}
    (hu : Fits P (fun s ↦ (val (u s) : R))) (hv : Fits P (fun s ↦ (val (v s) : R)))
    (h : Fits P (fun s ↦ a * ((val (u s) : R) * val (v s)))) (x y : Bool) :
    Fits P (fun s ↦ a * ((val (u s ^^ x) : R) * val (v s ^^ y))) := by
  cases x <;> cases y
  · simpa using h
  · refine ((hu.mul a).sub h).congr ?_
    intro s _
    simp [complement]
    ring
  · refine ((hv.mul a).sub h).congr ?_
    intro s _
    simp [complement]
    ring
  refine ((((constant a).sub (hu.mul a)).sub (hv.mul a)).add h).congr ?_
  intro s _
  simp [complement]
  ring

end

/-! ## Labels for an embedding of pairwise parities -/

section

variable {n b d : ℕ} {R : Type} [CommRing R]
local notation "Words" => Fin n → Bool
local notation "Slot" => Fin b × Option (Fin d) × Option (Fin d)
local notation "Point" => Option (Fin d)

variable (ι : (Fin b × Option (Fin d) × Option (Fin d)) ↪ Fin n)

def anchor (i : Fin b) (x : Point) (s : Words) :=
  x.elim false (fun j ↦ s (ι (i,some j,none)))

def parity (i : Fin b) (x y : Point) (s : Words) :=
  anchor ι i x s ^^ anchor ι i y s

/-- The zero parity needs no coordinate. Store an extra copy of the
first bit on the diagonal to keep the other entries balanced. -/
def second (x y : Point) : Point := if x = y then none else y

noncomputable def code (s : Words) : Words :=
  Function.extend ι (fun u ↦ parity ι u.1 u.2.1 (second u.2.1 u.2.2) s) (fun _ ↦ false)

def roots : Finset (Fin n) :=
  Finset.univ.image (fun p : Fin b × Fin d ↦ ι (p.1,some p.2,none))

theorem roots_card : (roots ι).card = b*d := by
  have hi : Function.Injective (fun p : Fin b × Fin d ↦ ι (p.1,some p.2,none)) := by
    intro x y he
    exact Prod.ext (by simpa using congrArg Prod.fst (ι.injective he))
      (by simpa using congrArg (fun t ↦ t.2.1) (ι.injective he))
  rw [roots,Finset.card_image_of_injective _ hi]
  simp

abbrev Label := (↥((roots ι)ᶜ : Finset (Fin n)) → Bool)

noncomputable def record (s : Words) : Label ι :=
  fun i ↦ s i.1 ^^ code ι s i.1

def pad (l : Label ι) (j : Fin n) : Bool :=
  if h : j ∈ (roots ι)ᶜ then l ⟨j,h⟩ else false

theorem card : Fintype.card (Label ι) = 2^(n-b*d) := by
  simp [Label,roots_card]

theorem code_at (s : Words) (u : Slot) :
    code ι s (ι u) = parity ι u.1 u.2.1 (second u.2.1 u.2.2) s :=
  ι.injective.extend_apply _ _ _

theorem code_outside (s : Words) (j : Fin n) (h : j ∉ Set.range ι) :
    code ι s j = false := by
  exact Function.extend_apply' _ _ _ h

theorem code_root (s : Words) (j : Fin n) (h : j ∈ roots ι) : code ι s j = s j := by
  obtain ⟨⟨i,x⟩,_,rfl⟩ := Finset.mem_image.mp h
  simp [code_at,second,parity,anchor]

theorem pad_eq (s : Words) (j : Fin n) :
    pad ι (record ι s) j = (s j ^^ code ι s j) := by
  by_cases hj : j ∈ roots ι
  · simp [pad,hj,code_root ι s j hj]
  simp [pad,hj,record]

theorem actual (l : Label ι) (s : Words) (h : record ι s = l) (j : Fin n) :
    (code ι s j ^^ pad ι l j) = s j := by
  rw [← h,pad_eq]
  cases s j <;> cases code ι s j <;> rfl

theorem recover_code (l : Label ι) (s : Words) (h : record ι s = l) (j : Fin n) :
    (s j ^^ pad ι l j) = code ι s j := by
  rw [← h,pad_eq]
  cases s j <;> cases code ι s j <;> rfl

end

/-! ## The top-weight product within a group -/

section

variable {n b d : ℕ} {R : Type} [CommRing R]
local notation "Words" => Fin n → Bool
local notation "Point" => Option (Fin d)

variable (ι : (Fin b × Option (Fin d) × Option (Fin d)) ↪ Fin n)

theorem polar (a t : R) (h : a = 2*t) (ha : a + a = 0) (x y u v : Bool) :
    a * ((val (x ^^ y) : R) * val (u ^^ v)) =
      t * (val (x ^^ v) + val (y ^^ u) - val (x ^^ u) - val (y ^^ v)) := by
  subst a
  cases x <;> cases y <;> cases u <;> cases v <;>
    simp [val] <;> first | ring1 | linear_combination ha

def same (l : Label ι) (s : Words) := record ι s = l

theorem fits_code (l : Label ι) (j : Fin n) :
    Fits (same ι l) (fun s ↦ (val (code ι s j) : R)) := by
  apply ((bit (R := R) j).flip (pad ι l j)).congr
  intro s hs
  exact congrArg val (recover_code ι l s hs j)

theorem fits_parity (l : Label ι) (i : Fin b) (x y : Point) :
    Fits (same ι l) (fun s ↦ (val (parity ι i x y s) : R)) := by
  by_cases h : x = y
  · apply (constant (0:R)).congr
    intro s _
    simp [parity,h,val]
  simpa only [code_at,second,ite_eq_right h] using (fits_code (R := R) ι l (ι (i,x,y)))

theorem fits_product (l : Label ι) (i : Fin b) (x y u v : Point)
    (a t : R) (h : a = 2*t) (ha : a + a = 0) :
    Fits (same ι l) (fun s ↦ a * (val (s (ι (i,x,y))) * val (s (ι (i,u,v))))) := by
  have hp := fits_parity (R := R) ι l i
  have he (w z : Point) : Fits (same ι l)
      (fun s ↦ a * (val (parity ι i x w s) * val (parity ι i u z s))) := by
    refine (((((hp x z).add (hp w u)).sub (hp x u)).sub (hp w z)).mul t).congr ?_
    intro s _
    exact (polar a t h ha _ _ _ _).symm
  apply (Fits.product (hp x (second x y)) (hp u (second u v)) (he _ _) (pad ι l (ι (i,x,y)))
    (pad ι l (ι (i,u,v)))).congr
  intro s hs
  have hx := actual ι l s hs (ι (i,x,y))
  have hu := actual ι l s hs (ι (i,u,v))
  simp only [code_at] at hx hu
  simp only [hx,hu]

end

/-! ## Which columns have an affine representation -/

section

variable {n b d : ℕ} {R : Type} [CommRing R]
local notation "Words" => Fin n → Bool

variable (ι : (Fin b × Option (Fin d) × Option (Fin d)) ↪ Fin n)

def Together (j m : Fin n) : Prop :=
  ∃ i x y u v, j = ι (i,x,y) ∧ m = ι (i,u,v)

def Half (a : R) : Prop := (∃ t, a = 2 * t) ∧ a + a = 0

def Allowed (j m : Fin n) (a : R) : Prop :=
  j = m ∨ j ∉ Set.range ι ∨ m ∉ Set.range ι ∨ a = 0 ∨ Together ι j m ∧ Half a

theorem known (l : Label ι) (s : Words) (hs : same ι l s) (j : Fin n)
    (h : j ∉ Set.range ι) : pad ι l j = s j := by
  simpa only [code_outside ι s j h,Bool.false_xor] using actual ι l s hs j

theorem fits_pair (l : Label ι) (j m : Fin n) (a : R) (h : Allowed ι j m a) :
    Fits (same ι l) (fun s ↦ a * (val (s j) * val (s m))) := by
  rcases h with rfl | hj | hm | rfl | ⟨⟨i,x,y,u,v,rfl,rfl⟩,⟨t,ht⟩,ha⟩
  · apply ((bit j).mul a).congr
    intro s _
    cases s j <;> simp [val]
  · apply (((bit m).mul (val (pad ι l j))).mul a).congr
    intro s hs
    rw [known ι l s hs j hj]
  · apply (((bit j).mul (val (pad ι l m))).mul a).congr
    intro s hs
    rw [known ι l s hs m hm,mul_comm (val (s m))]
  · apply (constant (0:R)).congr
    intro s _
    simp
  · exact fits_product ι l i x y u v a t ht ha

def Retain (m : GSWBinaryRandomization.Monomial n) (a : R) : Prop :=
  match m with
  | .zero | .linear _ => True
  | .quadratic i j => Allowed ι i j a

theorem fits_term (l : Label ι) (m : GSWBinaryRandomization.Monomial n)
    (a : R) (h : Retain ι m a) :
    Fits (same ι l) (fun s ↦ a * GSWBinaryRandomization.monomialValue m (binaryEmbed s)) := by
  cases m with
  | zero => exact constant (a * 0)
  | linear i => exact (bit i).mul a
  | quadratic i j => exact fits_pair ι l i j a h

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeXor
