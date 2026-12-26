import FormalProof4FHE.LWE.GSWOneCircularNativeTopSecurity

/-! # Parity coordinates at arbitrary even weights -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeCarry
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)

open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)

open NativeXor (Layout Label pad record anchor parity code Fits val same)
open NativeHints (reference address relevant expose upperPart body observeBody penalty)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
  (observe blank levelRow Index)
open GSWQuadraticPreimageGSW

/-! ## A correction at twice the gadget weight -/

section

variable {n d : ℕ} {R : Type} [CommRing R]
local notation "Slot" => Fin 1 × Option (Fin d) × Option (Fin d)
variable (ι : Layout n 1 d)

def direction (x : Bool) : R := if x then -1 else 1

theorem flip (x t : Bool) :
    (val (x ^^ t) : R) = val t + direction t * val x := by
  cases x <;> cases t <;> simp [val,direction]

theorem polar (a t : R) (h : a = 2*t) (x y u v : Bool) :
    a * (val (x ^^ y) * val (u ^^ v) -
        2*(val (x ^^ y) * val (u ^^ v) * val (x ^^ u))) =
      t * (val (x ^^ v) + val (y ^^ u) - val (x ^^ u) - val (y ^^ v)) := by
  subst a
  cases x <;> cases y <;> cases u <;> cases v <;> simp [val] <;> ring

theorem product {P : Bits n → Prop} {x y : Bits n → Bool} (z : Bits n → R)
    (a : R) (p q : Bool)
    (hx : Fits P (fun s ↦ (val (x s) : R))) (hy : Fits P (fun s ↦ (val (y s) : R)))
    (h : Fits P (fun s ↦ a*(val (x s)*val (y s) - 2*z s))) :
    Fits P (fun s ↦ a*(val (x s ^^ p)*val (y s ^^ q) - 2*(direction p*direction q*z s))) := by
  apply (((NativeXor.constant (P := P) (a*val p*val q)).add
    (hx.mul (a*direction p*val q))).add
    ((hy.mul (a*direction q*val p)).add (h.mul (direction p*direction q)))).congr
  intro s _
  rw [flip,flip]
  ring

noncomputable def lead (s : Bits n) : Fin n → Bool :=
  Function.extend ι (fun p ↦ anchor ι p.1 p.2.1 s) (fun _ ↦ false)

theorem lead_at (s : Bits n) (p : Slot) : lead ι s (ι p) = anchor ι p.1 p.2.1 s :=
  ι.injective.extend_apply _ _ _

noncomputable def turn (s : Bits n) (i j : Fin n) : R :=
  direction (pad ι (record ι s) i)*direction (pad ι (record ι s) j)*
    (val (code ι s i)*val (code ι s j)*val (lead ι s i ^^ lead ι s j))

theorem turn_symm (s : Bits n) (i j : Fin n) :
    (turn ι s i j : R) = turn ι s j i := by
  unfold turn
  rw [Bool.xor_comm]
  ring

theorem turn_values (s : Bits n) (i j : Fin n) :
    (turn ι s i j : R) = 0 ∨ (turn ι s i j : R) = 1 ∨ (turn ι s i j : R) = -1 := by
  unfold turn
  cases code ι s i <;> cases code ι s j <;> cases lead ι s i ^^ lead ι s j <;>
    simp [val]
  cases pad ι (record ι s) i <;> cases pad ι (record ι s) j <;> simp [direction]

end

/-! ## The corrected products are affine given a parity label -/

section

variable {n d : ℕ} {R : Type} [CommRing R]
local notation "Pt" => Option (Fin d)
variable (ι : Layout n 1 d)

theorem inside (l : Label ι) (a t : R) (ha : a = 2*t) (i : Fin 1) (x y u v : Pt) :
    Fits (same ι l) (fun s ↦ a*(val (s (ι (i,x,y))) * val (s (ι (i,u,v))) -
      2*turn ι s (ι (i,x,y)) (ι (i,u,v)))) := by
  let w := NativeXor.second x y
  let z := NativeXor.second u v
  let f := parity ι i x w
  let g := parity ι i u z
  let H := fun s ↦ (val (f s):R) * val (g s) * val (parity ι i x u s)
  have hp := NativeXor.fits_parity (R := R) ι l i
  have he : Fits (same ι l) (fun s ↦ a*(val (f s)*val (g s) - 2*H s)) := by
    apply (((((hp x z).add (hp w u)).sub (hp x u)).sub (hp w z)).mul t).congr
    intro s _
    exact (polar a t ha _ _ _ _).symm
  apply (product H a (pad ι l (ι (i,x,y))) (pad ι l (ι (i,u,v))) (hp x w) (hp u z) he).congr
  intro s hs
  change record ι s = l at hs
  rw [← NativeXor.actual ι l _ hs (ι (i,x,y)),← NativeXor.actual ι l _ hs (ι (i,u,v))]
  unfold turn
  simp only [hs,NativeXor.code_at,lead_at]
  rfl

theorem affine_pair (l : Label ι) (a t : R) (ha : a = 2*t) (i j : Fin n) :
    Fits (same ι l) (fun s ↦ a * (val (s i)*val (s j) - 2 * turn ι s i j)) := by
  by_cases h : i ∈ Set.range ι ∧ j ∈ Set.range ι
  · obtain ⟨⟨⟨b,x,y⟩,rfl⟩,⟨⟨c,u,v⟩,rfl⟩⟩ := h
    rw [Subsingleton.elim c b]
    exact inside ι l a t ha b x y u v
  have ho := not_and_or.mp h
  have he : NativeXor.Allowed ι i j a := .inr (ho.imp_right Or.inl)
  apply (NativeXor.fits_pair ι l i j a he).congr
  intro s _
  rcases ho with hi|hj
  · simp [turn,NativeXor.code_outside ι s i hi,val]
  · simp [turn,NativeXor.code_outside ι s j hj,val]

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeCarry
