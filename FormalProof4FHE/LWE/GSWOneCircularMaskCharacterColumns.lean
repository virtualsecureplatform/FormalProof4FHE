import FormalProof4FHE.LWE.GSWOneCircularCharacterShiftComparison
import FormalProof4FHE.LWE.GSWOneCircularNativeParityFamily

/-! # Polynomial restrictions on active LWE rows -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.MaskCharacter
open Finset

open MajorityBasis (Degree input bits)
open MajorityTransfer (Cube)
open Matrix
open GSWSelfKey Prediction

/-! ## Binary mask changes on disjoint blocks of active rows -/

section
variable {n a m t d q : ℕ}
local notation "R" => ZMod q
local notation "Pos" => Fin a
local notation "Secret" => Bits n
local notation "Mask" => Matrix (Fin n) (Fin a) (ZMod q)
local notation "Point" => Cube m t
local notation "Ix" => Fin t × Fin (2*m+1)
local notation "Sel" => (Fin t × Fin (2*m+1)) ↪ Fin n

noncomputable def vector (e : Sel) (z : R) (X : Point) : Fin n → R :=
  ∑ b : Ix, Pi.single (e b) (if b.2 ∈ X b.1 then z else 0)

noncomputable def column (e : Sel) (j : Pos) (z : R) (X : Point) : Mask :=
  fun i c ↦ if j = c then vector e z X i else 0

theorem active (e : Sel) (z : R) (X : Point) (b : Ix) :
    vector e z X (e b) = if b.2 ∈ X b.1 then z else 0 := by
  rw [vector,Finset.sum_apply,sum_eq_single_of_mem b (mem_univ _),Pi.single_eq_same]
  exact fun c _ h ↦ Pi.single_eq_of_ne (fun he ↦ h (e.injective he.symm)) _

theorem outside (e : Sel) {i : Fin n} (hi : ¬ ∃ b, e b = i) (z : R) (X : Point) :
    vector e z X i = 0 := by
  rw [vector,Finset.sum_apply]
  exact sum_eq_zero fun b _ ↦ Pi.single_eq_of_ne (fun he ↦ hi ⟨b,he.symm⟩) _

theorem total (e : Sel) (s : Secret) (hs : ∀ b, s (e b) = true) (z : R) (X : Point) :
    binaryEmbed s ⬝ᵥ vector e z X = ∑ i, (X i).card • z := by
  simp only [vector,dotProduct_sum,dotProduct_single,binaryEmbed,hs,↓reduceIte,
    one_mul,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const]

theorem effect (e : Sel) (s : Secret) (hs : ∀ b, s (e b) = true) (j : Pos)
    (z : R) (X : Point) :
    binaryEmbed s ᵥ* column e j z X =
      Pi.single j (∑ i, (X i).card • z) := by
  funext c
  by_cases h : c = j
  · subst c
    simpa [vecMul,column] using total e s hs z X
  simp [vecMul,column,Ne.symm h]

end

/-! ## Binary polynomials in functions of one mask row and all responses -/

section
variable {n a m t d q : ℕ}
local notation "R" => ZMod q
local notation "K" => ZMod 2
local notation "Pos" => Fin a
local notation "Mask" => Matrix (Fin n) (Fin a) (ZMod q)
local notation "Body" => Fin a → ZMod q
local notation "Raw" => BatchTranscript (ZMod q) n a
local notation "Point" => Cube m t
local notation "Ix" => Fin t × Fin (2*m+1)
local notation "Sel" => (Fin t × Fin (2*m+1)) ↪ Fin n

def rows (q n a : ℕ) : Set (BatchTranscript (ZMod q) n a → K) :=
  {f | (∃ g : (Fin a → ZMod q) → K, f = fun X ↦ g X.2) ∨
       ∃ (i : Fin n) (g : (Fin a → ZMod q) → (Fin a → ZMod q) → K),
         f = fun X ↦ g (X.1 i) X.2}

theorem unary (b : Ix) (c₀ c₁ : K) :
    Degree (bits m t) 1 (fun X ↦ if b.2 ∈ X b.1 then c₁ else c₀) := by
  have he : (fun X : Point ↦ if b.2 ∈ X b.1 then c₁ else c₀) =
      (fun X ↦ c₀ + input b.1 b.2 X * (c₁ - c₀)) := by
    funext X
    by_cases h : b.2 ∈ X b.1 <;> simp [MajorityBasis.input,MajorityBasis.bit,h]
  rw [he]
  have hv : Degree (bits m t) 1 (input b.1 b.2) := .var ⟨b.1,b.2,rfl⟩
  exact .plus (.const 1 c₀) (.times hv (.const 0 (c₁-c₀)))

theorem row (e : Sel) (j : Pos) (z : R) (A : Mask) (v : Body)
    {f : Raw → K} (h : f ∈ rows q n a) :
    Degree (bits m t) 1 (fun X ↦ f (A + column e j z X,v)) := by
  rcases h with ⟨g,rfl⟩ | ⟨i,g,rfl⟩
  · exact .const 1 (g v)
  let r (u : R) : Body := fun c ↦ A i c + if j = c then u else 0
  change Degree _ _ (fun X ↦ g (r (vector e z X i)) v)
  by_cases hi : ∃ b, e b = i
  · obtain ⟨b,hb⟩ := hi
    have hh (X : Point) : vector e z X i = if b.2 ∈ X b.1 then z else 0 :=
      hb ▸ active e z X b
    simp only [hh,apply_ite r,apply_ite (fun w ↦ g w v)]
    exact unary b (g (r 0) v) (g (r z) v)
  simp only [outside e hi]
  exact .const 1 (g (r 0) v)

theorem restrict (e : Sel) (j : Pos) (z : R) (A : Mask) (v : Body)
    {P : Raw → K} (h : Degree (rows q n a) d P) :
    Degree (bits m t) d (fun X ↦ P (A + column e j z X,v)) :=
  MajorityBasis.subst h _ (fun _ hf ↦ row e j z A v hf)

end

end FormalProof4FHE.LWE.GSWOneCircular.MaskCharacter
