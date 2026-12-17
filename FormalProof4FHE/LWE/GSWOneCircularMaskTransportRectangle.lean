import FormalProof4FHE.LWE.GSWOneCircularMaskTransportTail

/-! # Two independent factors for the full stored gadget -/

open Matrix OracleComp
open scoped FormalProof4FHE BigOperators ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Mask.Transport.Rectangle
open Restriction Prediction GSWSampling GSWSelfKey Tangent Tangent.Clique
  Extrapolate GSWQuadraticPreimageGSW

variable {q d n : ℕ} [NeZero q] (g : GSWGadget.Parameters q) (p : ℕ)
local notation "M" => errorCount g n p
local notation "V" => (Fin n → ZMod q)
local notation "R" => Raw g p d n

def form (x y : V) : Fin M → ZMod q :=
  Fin.addCases (fun _ ↦ 0) fun j ↦ dotProduct x ((quadratic g n j).mulVec y)

def slope (x y : V) : Masks q n M :=
  Layout.affine g n p + (show Masks q n M from fun i ↦ Fin.addCases (fun _ ↦ 0) fun j ↦
    ((quadratic g n j).mulVec y + vecMul x (quadratic g n j)) i)

theorem expand (s x y : V) :
    vecMul s (slope g p x y) - form g p x y =
      vecMul s (Layout.affine g n p) + Layout.cross g n p s - form g p (s-x) (s-y) := by
  rw [slope, vecMul_add]
  funext j
  simp only [Pi.sub_apply, Pi.add_apply]
  refine Fin.addCases (m := p) (n := columns g n) (fun i ↦ ?_) (fun i ↦ ?_) j
  · simp [Layout.cross, form, vecMul, dotProduct]
  · simp only [form, Layout.cross, Fin.addCases_right]
    simp only [vecMul, Fin.addCases_right, mulVec_sub, sub_dotProduct, dotProduct_sub]
    change (_ + dotProduct s ((quadratic g n i).mulVec y + vecMul x (quadratic g n i))) - _ = _
    rw [dotProduct_add]
    rw [dotProduct_comm s (vecMul _ _), ← dotProduct_mulVec]
    abel

variable (e : Block.Pool.LayoutAt d n)
abbrev Seed (q d : ℕ) := (Fin d → ZMod q) × (Fin d → ZMod q)

def center (b : Bits (n-d)) (u : Fin d → ZMod q) : V :=
  join e _ (u,binaryEmbed b)

def patch (b : Bits (n-d)) (j : Seed q d) : R :=
  let x := center e b j.1
  let y := center e b j.2
  let H := (masks e).symm (slope g p x y)
  (H.1, form g p x y - vecMul (binaryEmbed b) H.2)

def plans (j : Seed q d) : Plan g p d n := fun z ↦ Equiv.subRight (patch g p e z.1 j)

def factors (a : Bits d) : Equiv.Perm (Seed q d) :=
  Equiv.prodCongr (Equiv.subLeft (binaryEmbed a)) (Equiv.subLeft (binaryEmbed a))

def perturb (j : Seed q d) := form g p (join e _ (j.1,0)) (join e _ (j.2,0))

theorem public_zero (j : Seed q d) (i : Fin p) :
    perturb g p e j (Fin.castAdd (columns g n) i) = 0 := by
  simp [perturb,form]

theorem phase (a : Bits d) (b : Bits (n-d)) (j : Seed q d) :
    vecMul (binaryEmbed a) (patch g p e b j).1 - (patch g p e b j).2 =
      Direct.signal g p (join e Bool (a,b)) ∅ - perturb g p e (factors a j) := by
  let s := (binaryEmbed (join e Bool (a,b)) : V)
  have hs (u : Fin d → ZMod q) : s - center e b u = join e _ (binaryEmbed a - u,0) := by
    funext i
    obtain ⟨t,rfl⟩ := e.surjective i
    cases t <;> simp [s, binaryEmbed, center, join]
  let L := slope g p (center e b j.1) (center e b j.2)
  have he := joined e a b ((masks e).symm L).1 ((masks e).symm L).2
  rw [Prod.mk.eta, Equiv.apply_symm_apply] at he
  have hz : Layout.cross g n p (offset (join e Bool (a,b)) ∅) = 0 := by
    funext i
    refine Fin.addCases (m := p) (n := columns g n) (fun i ↦ ?_) (fun i ↦ ?_) i <;>
      simp [Layout.cross, offset, dotProduct] <;> rfl
  unfold patch
  dsimp only
  rw [sub_sub_eq_add_sub, ← he, Direct.signal, hz, sub_zero]
  change vecMul s L - _ = _
  unfold L
  rw [expand, hs, hs]
  rfl

end FormalProof4FHE.LWE.GSWOneCircular.Mask.Transport.Rectangle
