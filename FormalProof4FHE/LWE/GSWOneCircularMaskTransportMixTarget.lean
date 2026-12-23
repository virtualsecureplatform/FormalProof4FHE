import FormalProof4FHE.LWE.GSWOneCircularMaskTransportMixHash

/-! # A simultaneous public table for the fixed GSW coefficients -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Mask.Transport.Mix
open Restriction Prediction GSWSelfKey GSWSampling GSWQuadraticPreimageGSW Layer LeftoverHash

variable {q d n : ℕ} [NeZero q] (g : GSWGadget.Parameters q) (p : ℕ)
  (e : Block.Pool.LayoutAt d n)
local notation "M" => errorCount g n p

def source : Fin p → Fin M := Fin.castAdd (columns g n)

theorem public_rows (C : Solver q d p M) :
    ∀ j ∈ (update (source g p) C).source, j.val < p := by
  intro j hj
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj
  exact i.isLt

def target (j : Fin M) (i k : Fin d) : ZMod q :=
  Fin.addCases (n := columns g n) (fun _ ↦ 0) (fun c ↦ quadratic g n c (e (.inl i)) (e (.inl k))) j

theorem target_left (x : Fin p) (i : Fin d) : target g p e (source g p x) i = 0 := by
  funext k
  exact Fin.addCases_left (motive := fun _ : Fin (p + columns g n) ↦ ZMod q)
    (left := fun _ ↦ 0) (right := fun c ↦ quadratic g n c (e (.inl i)) (e (.inl k))) x

theorem target_right (x : Fin (columns g n)) (i k : Fin d) :
    target g p e (Fin.natAdd p x) i k = quadratic g n x (e (.inl i)) (e (.inl k)) :=
  Fin.addCases_right (motive := fun _ : Fin (p + columns g n) ↦ ZMod q)
    (left := fun _ ↦ 0) (right := fun c ↦ quadratic g n c (e (.inl i)) (e (.inl k))) x

theorem target_phase (j : Fin M) (s : Bits d) :
    (∑ i, binaryEmbed s i * dotProduct (binaryEmbed s) (target g p e j i)) =
      internal e g p s j := by
  unfold internal Layout.cross
  refine Fin.addCases (m := p) (n := columns g n) (fun i ↦ ?_) (fun c ↦ ?_) j
  · change (∑ k, binaryEmbed s k * dotProduct (binaryEmbed s) (target g p e (source g p i) k)) = _
    simp [target_left]
  simp only [target_right, Fin.addCases_right, dotProduct, mulVec]
  conv_rhs => rw [← e.sum_comp, Fintype.sum_sum_type]
  have he (i : Fin n) :
      (∑ k, quadratic g n c i k * Restriction.hidden e s k) =
        ∑ k, binaryEmbed s k * quadratic g n c i (e (.inl k)) := by
    rw [← e.sum_comp, Fintype.sum_sum_type]
    simp [Restriction.hidden, join, mul_comm]
  simp only [he]
  simp [Restriction.hidden, join]

def Exact (C : Solver q d p M) (A : Table q d p) :=
  ∀ j i, binarySubsetSum A (C A j i) = target g p e j i

theorem match_row (C : Solver q d p M) (A : Table q d p) (h : Exact g p e C A)
    (j : Fin M) (i : Fin d) : row (source g p) C A j i = target g p e j i := by
  unfold row weights
  split
  next hj =>
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hj
    rw [target_left]
    simp [binarySubsetSum]
  exact h j i

theorem match_phase (C : Solver q d p M) (A : Masks q d M)
    (h : Exact g p e C (read (source g p) A)) (s : Bits d) :
    (update (source g p) C).signal s 0 A = internal e g p s := by
  funext j
  simp only [clean, phase, match_row g p e C _ h, target_phase]

theorem match_flat (C : Solver q d p M) (A : Masks q d M)
    (h : Exact g p e C (read (source g p) A)) (L : ℕ) (j : Fin M) :
    Fit.Flat (Fit.inner g p e (update (source g p) C) A j) L := by
  by_cases hd : d = 0
  · exact Or.inl hd
  refine Or.inr ⟨⟨0,by omega⟩,0,fun i k _ _ _ ↦ ?_⟩
  simpa [Fit.reduced, Fit.inner, match_phase g p e C A h] using (Fit.zero_le (q := q) L)

def split : Table q d p × Table q d (columns g n) ≃ Masks q d M where
  toFun X i := Fin.addCases (fun j ↦ X.1 j i) (fun j ↦ X.2 j i)
  invFun A := (read (source g p) A, fun j i ↦ A i (Fin.natAdd p j))
  left_inv X := by
    apply Prod.ext <;> funext j i <;> simp [read,source]
  right_inv A := by
    ext i j
    refine Fin.addCases (m := p) (n := columns g n) (fun u ↦ ?_) (fun v ↦ ?_) j <;>
      simp [source,read]

theorem uniform :
    evalDist (read (source g p) <$> ($ᵗ Masks q d M)) = evalDist ($ᵗ Table q d p) := by
  let E := split (d := d) (n := n) g p
  have h := evalDist_map_eq_of_evalDist_eq (evalDist_map_bijective_uniform_cross
    (α := Table q d p × Table q d (columns g n)) E E.bijective) (read (source g p))
  have he : read (source g p) ∘ E = Prod.fst := funext fun x ↦ congrArg Prod.fst (E.left_inv x)
  rw [← comp_map, he, evalDist_map_fst_uniformSample_prod] at h
  exact h.symm

theorem risk_le (C : Solver q d p M) (L : ℕ) :
    Fit.innerRisk g p e (update (source g p) C) L ≤
      Pr[fun A ↦ ¬Exact g p e C A | ($ᵗ Table q d p)].toReal := by
  unfold Fit.innerRisk
  apply ENNReal.toReal_mono probEvent_ne_top
  rw [← probEvent_congr' (fun _ _ ↦ Iff.rfl) (uniform (d := d) g p), probEvent_map]
  apply probEvent_mono''
  intro A hf h
  exact hf (match_flat g p e C A h _)

end FormalProof4FHE.LWE.GSWOneCircular.Mask.Transport.Mix
