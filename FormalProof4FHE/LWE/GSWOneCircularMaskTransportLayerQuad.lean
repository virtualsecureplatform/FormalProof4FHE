import FormalProof4FHE.LWE.GSWOneCircularMaskTransportLayer

/-! # Exchange differences of the actual GSW phase and source-body updates -/

open Matrix
open scoped FormalProof4FHE
namespace FormalProof4FHE.LWE.GSWOneCircular.Mask.Transport.Layer
open Restriction Prediction GSWSelfKey GSWSampling Tangent.Clique

variable {n q d m : ℕ}
local notation "Sets" => Finset (Fin d)

def bits (S : Sets) : Bits d := fun i ↦ decide (i ∈ S)

def LinearOnLayer (F : Sets → ZMod q) : Prop :=
  ∀ i j S T, i ∉ S → j ∈ S → i ∉ T → j ∈ T → diff F i j S = diff F i j T

variable {F G : Finset (Fin d) → ZMod q}

theorem bit (k : Fin d) : LinearOnLayer (fun S ↦ (binaryEmbed (bits S) k : ZMod q)) := by
  intro i j S T a b c e
  by_cases h : k = i
  · simp [diff, bits, binaryEmbed, step, h, a, c]
  by_cases r : k = j
  · simp [diff, bits, binaryEmbed, step, r, b, e, show j ≠ i by grind]
  simp [diff, bits, binaryEmbed, step, h, r]

theorem LinearOnLayer.quad (hf : LinearOnLayer F) : Quadratic F := by
  intro i j u v hi hj S T a b c e l r t w
  have h (U : Sets) (x : i ∉ U) (y : j ∈ U) : diff (diff F i j) u v U = 0 := by
    unfold diff
    exact sub_eq_zero.mpr (hf i j _ _ (by simp [step,hi,x]) (by simp [step,hj,y]) x y)
  rw [h S a b, h T l r]

theorem LinearOnLayer.prod (hf : LinearOnLayer F) (hg : LinearOnLayer G) :
    Quadratic (fun S ↦ F S * G S) := by
  intro i j u v hi hj S T a b c e l r t w
  have h (U : Sets) (x : i ∉ U) (y : j ∈ U) :
      diff (diff (fun X ↦ F X * G X) i j) u v U =
        diff F i j U * diff G u v U + diff G i j U * diff F u v U := by
    have ex : i ∉ step u v U := by simp [step,hi,x]
    have ey : j ∈ step u v U := by simp [step,hj,y]
    have f := hf i j _ U ex ey x y
    have g := hg i j _ U ex ey x y
    simp only [diff] at f g ⊢
    rw [sub_eq_iff_eq_add.mp f, sub_eq_iff_eq_add.mp g]
    ring
  rw [h S a b, h T l r, hf i j S T a b l r, hg i j S T a b l r,
    hf u v S T c e t w, hg u v S T c e t w]

theorem Quadratic.add (hf : Quadratic F) (hg : Quadratic G) :
    Quadratic (fun S ↦ F S + G S) := by
  intro i j u v hi hj S T a b c e l r t w
  have h (U : Sets) : diff (diff (fun X ↦ F X + G X) i j) u v U =
      diff (diff F i j) u v U + diff (diff G i j) u v U := by simp only [diff]; abel
  rw [h,h, hf i j u v hi hj S T a b c e l r t w, hg i j u v hi hj S T a b c e l r t w]

theorem Quadratic.sub (hf : Quadratic F) (hg : Quadratic G) :
    Quadratic (fun S ↦ F S - G S) := by
  intro i j u v hi hj S T a b c e l r t w
  have h (U : Sets) : diff (diff (fun X ↦ F X - G X) i j) u v U =
      diff (diff F i j) u v U - diff (diff G i j) u v U := by simp only [diff]; abel
  rw [h,h, hf i j u v hi hj S T a b c e l r t w, hg i j u v hi hj S T a b c e l r t w]

theorem const (x : ZMod q) : LinearOnLayer (d := d) (fun _ ↦ x) := by
  intro _ _ _ _ _ _ _ _
  rfl

theorem linearSum {ι : Type} [Fintype ι] (X : ι → Sets → ZMod q)
    (h : ∀ i, LinearOnLayer (X i)) : LinearOnLayer (fun S ↦ ∑ i, X i S) := by
  intro i j S T a b c e
  simp only [diff, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ h k i j S T a b c e

theorem quadSum {ι : Type} [Fintype ι] (X : ι → Sets → ZMod q)
    (h : ∀ i, Quadratic (X i)) : Quadratic (fun S ↦ ∑ i, X i S) := by
  intro i j u v hi hj S T a b c e l r t w
  simp only [diff, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ h k i j u v hi hj S T a b c e l r t w

theorem LinearOnLayer.scale (hf : LinearOnLayer F) (x : ZMod q) :
    LinearOnLayer (fun S ↦ F S * x) := by
  intro i j S T a b c e
  simp only [diff, ← sub_mul]
  exact congrArg (· * x) (hf i j S T a b c e)

variable [NeZero q]

omit [NeZero q] in
theorem linearMask (A : Masks q d m) (j : Fin m) :
    LinearOnLayer (fun S ↦ vecMul (binaryEmbed (bits S)) A j) :=
  linearSum (fun i S ↦ binaryEmbed (bits S) i * A i j) (fun i ↦ (bit i).scale _)

theorem copies (C : Copies q d m) (A : Masks q d m) (j : Fin m) :
    Quadratic (fun S ↦ C.update.signal (bits S) 0 A j) := by
  simp only [Copies.signal, add_zero]
  by_cases hj : j ∈ C.sources
  · simp only [hj, ↓reduceIte]
    exact (const _).quad
  simp only [hj, ↓reduceIte]
  apply Quadratic.sub _ (const _).quad
  apply Quadratic.add (linearMask _ _).quad
  unfold Copies.term
  cases C.route (C.read A) j with
  | none => exact (const _).quad
  | some t => exact (bit t.1).prod (linearMask A t.2)

variable (g : GSWGadget.Parameters q) (p : ℕ) (e : Block.Pool.LayoutAt d n)
  (b : Bits (n-d))

omit [NeZero q] in
theorem coord (i : Fin n) :
    LinearOnLayer (fun S ↦ (binaryEmbed (join e Bool (bits S,b)) i : ZMod q)) := by
  obtain ⟨x,rfl⟩ := e.surjective i
  cases x with
  | inl i => simpa [join, binaryEmbed] using (bit (q := q) i)
  | inr j => simpa [join, binaryEmbed] using
      (const (d := d) (binaryEmbed b j : ZMod q))

theorem target (j : Fin (errorCount g n p)) :
    Quadratic (fun S ↦ Direct.signal g p (join e Bool (bits S,b)) ∅ j) := by
  have ht (s : Bits n) := Shear.quadratic g p s
  unfold Shear.missing at ht
  simp_rw [fun s ↦ sub_eq_iff_eq_add.mp (ht s), Pi.add_apply]
  apply Quadratic.add
  · unfold Layout.cross
    revert j
    apply Fin.addCases
    · intro i
      simp only [Fin.addCases_left]
      exact (const _).quad
    intro j
    simp only [Fin.addCases_right, dotProduct, mulVec]
    apply quadSum
    intro i
    apply (coord e b i).prod
    apply linearSum
    intro k
    simp only [mul_comm (GSWQuadraticPreimageGSW.quadratic g n j i k)]
    exact (coord e b k).scale _
  · apply LinearOnLayer.quad
    unfold vecMul dotProduct
    apply linearSum
    intro i
    exact (coord e b i).scale _

end FormalProof4FHE.LWE.GSWOneCircular.Mask.Transport.Layer
