import FormalProof4FHE.LWE.GSWOneCircularHintGramFamily
import FormalProof4FHE.LWE.GSWOneCircularRecycle

/-! # Independent noisy blocks sharing the same secret and first column -/

open OracleComp
open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.Hint.Blocks
open Recycle FiniteProduct GSWSelfKey

variable {q n r m : ℕ} [NeZero q]

abbrev Column (q n : ℕ) := Vec q n × ZMod q
abbrev Seed (q n : ℕ) := (Fin n → Bool) × Column q n
abbrev Tail (q n r : ℕ) := Fin r → Column q n
abbrev Draw (q n r : ℕ) := (Fin n → Bool) × BatchTranscript (ZMod q) n r

def column (n : ℕ) (χ : ProbComp (ZMod q)) : ProbComp (Column q n) := do
  let a ← $ᵗ Vec q n
  let e ← χ
  return (a,e)

def seed (n : ℕ) (χ : ProbComp (ZMod q)) : ProbComp (Seed q n) := do
  let s ← $ᵗ (Fin n → Bool)
  let c ← column n χ
  return (s,c)

def emit (s : Fin n → Bool) (A : Tail q n r) : BatchTranscript (ZMod q) n r :=
  (Matrix.of fun i j ↦ (A j).1 i, fun j ↦ dotProduct (binaryEmbed s) (A j).1 + (A j).2)

theorem draw_law (χ : ProbComp (ZMod q)) :
    evalDist (Pair.instanceDraw n r χ) = evalDist (do
      let s ← $ᵗ (Fin n → Bool)
      let A ← ProbComp.sampleIID r (column n χ)
      return (s, emit s A)) := by
  unfold Pair.instanceDraw
  refine evalDist_bind_congr' _ fun s ↦ ?_
  have hz := evalDist_fin_mOfFn_zip r (fun _ ↦ $ᵗ Vec q n) (fun _ ↦ χ)
  have hh := SharedRandomness.evalDist_bind_eq_of_evalDist_eq hz
    (fun A ↦ (pure (s, emit s A) : ProbComp (Draw q n r)))
  refine Eq.trans ?_ hh
  simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
  conv_lhs => rw [← evalDist_bind_bijective_uniform_cross rows rows.bijective]
  rw [evalDist_bind, ← evalDist_sampleIID_uniform, ← evalDist_bind]
  rfl

def unroll (r m : ℕ) (α : Type) : (Fin (m*r) → α) ≃ (Fin m → Fin r → α) where
  toFun f i j := f (finProdFinEquiv (i,j))
  invFun f k := f (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  left_inv f := by funext k; exact congrArg f (finProdFinEquiv.apply_symm_apply k)
  right_inv f := by funext i j; simp

theorem group_law {α : Type} [Fintype α] (r m : ℕ) (P : ProbComp α) :
    evalDist (ProbComp.sampleIID (m*r) P) =
      evalDist ((unroll r m α).symm <$> ProbComp.sampleIID m (ProbComp.sampleIID r P)) := by
  apply evalDist_ext
  intro A
  rw [probOutput_map_equiv]
  simp only [ProbComp.sampleIID, probOutput_fin_mOfFn]
  rw [← Equiv.prod_comp finProdFinEquiv (fun i ↦ Pr[= A i | P]), Fintype.prod_prod_type]
  rfl

def joined (x : Seed q n) (Y : Fin m → Tail q n r) : Draw q n (m*r+1) :=
  (x.1, emit x.1 (Fin.cons x.2 ((unroll r m _).symm Y)))

def grouped (n r m : ℕ) (χ : ProbComp (ZMod q)) : ProbComp (Draw q n (m*r+1)) := do
  let x ← seed n χ
  let Y ← ProbComp.sampleIID m (ProbComp.sampleIID r (column n χ))
  return joined x Y

theorem grouped_law (χ : ProbComp (ZMod q)) :
    evalDist (Pair.instanceDraw n (m*r+1) χ) = evalDist (grouped n r m χ) := by
  rw [draw_law]
  simp only [grouped, seed, bind_assoc, pure_bind]
  refine evalDist_bind_congr' _ fun s ↦ ?_
  simp only [ProbComp.sampleIID, Fin.mOfFn, bind_assoc, pure_bind]
  refine evalDist_bind_congr' _ fun c ↦ ?_
  have h := SharedRandomness.evalDist_bind_eq_of_evalDist_eq (group_law r m (column n χ))
    (fun A ↦ (pure (s, emit s (Fin.cons c A)) : ProbComp (Draw q n (m*r+1))))
  simpa only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind, joined,
    ProbComp.sampleIID] using h

def position (b : Fin m) : Fin (r+1) → Fin (m*r+1) :=
  Fin.cons 0 fun j ↦ (finProdFinEquiv (b,j)).succ

def slice (X : BatchTranscript (ZMod q) n (m*r+1)) (b : Fin m) :
    BatchTranscript (ZMod q) n (r+1) :=
  (Matrix.of fun i j ↦ X.1 i (position b j), fun j ↦ X.2 (position b j))

def small (x : Seed q n) (A : Tail q n r) : BatchTranscript (ZMod q) n (r+1) :=
  emit x.1 (Fin.cons x.2 A)

omit [NeZero q] in
theorem slice_joined (x : Seed q n) (Y : Fin m → Tail q n r) (b : Fin m) :
    slice (joined x Y).2 b = small x (Y b) := by
  have h (j : Fin (r+1)) :
      (Fin.cons x.2 ((unroll r m _).symm Y) : Tail q n (m*r+1)) (position b j) =
        (Fin.cons x.2 (Y b) : Tail q n (r+1)) j := by
    cases j using Fin.cases with
    | zero => simp [position]
    | succ j =>
      simp only [position, Fin.cons_succ]
      exact congrFun (congrFun ((unroll r m _).apply_symm_apply Y) b) j
  apply Prod.ext
  · ext i j
    simp only [slice, joined, small, emit, Matrix.of_apply, h]
  · funext j
    simp only [slice, joined, small, emit, h]

omit [NeZero q] in
theorem lin_slice (s : Fin n → Bool) (X : BatchTranscript (ZMod q) n (m*r+1)) (b : Fin m) :
    Fraction.lin s (slice (r := r) X b) 0 = Fraction.lin s X 0 := by
  simp [Fraction.lin, slice, position]

omit [NeZero q] in
theorem error_slice (s : Fin n → Bool) (X : BatchTranscript (ZMod q) n (m*r+1))
    (b : Fin m) (j : Fin (r+1)) :
    Carry.error s (slice X b) j = Carry.error s X (position b j) := rfl

end FormalProof4FHE.LWE.GSWOneCircular.Hint.Blocks
