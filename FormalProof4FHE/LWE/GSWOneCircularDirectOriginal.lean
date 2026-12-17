import FormalProof4FHE.LWE.GSWOneCircularDirectFlipFamily

/-! # Independent guesses per encrypted bit on a single original key -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators

namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Flip.Original
open GSWSampling GSWSelfKey Prediction Restriction Interaction GSWQuadraticPreimageGSW Extrapolate
  BinaryGuessCheck

variable {q n : ℕ} [NeZero q] (g : GSWGadget.Parameters q) (p : ℕ)
local notation "M" => errorCount g n p
local notation "Raw" => BatchTranscript (ZMod q) n (errorCount g n p)

abbrev Tape (n : ℕ) := Fin n → Bits n

def owner : Fin M → Option (Fin n) :=
  Fin.addCases (fun _ ↦ none) (fun c ↦ some (encryptedIndex g c))

theorem clean (s : Bits n) (c : Fin M) (v : Fin n) (ho : owner g p c = some v)
    (S : Groups n) (hv : v ∉ S) : signal g p s S c = signal g p s ∅ c := by
  revert ho
  refine Fin.addCases (m := p) (n := columns g n) (fun i ↦ ?_) (fun k ↦ ?_) c
  · simp [owner]
  simp only [owner, Fin.addCases_right, Option.some.injEq]
  intro he
  cases h : (fullLayout g n).coordinate k with
  | none => exact unchanged g p s S k (Or.inl h)
  | some j =>
    by_cases hj : j = encryptedIndex g k
    · exact unchanged g p s S k (Or.inr (hj ▸ h))
    apply sub_eq_zero.mp
    rw [pair_shift g p s S k j h hj, he, ite_eq_right (fun t ↦ hv t.1)]

def active (j : ℕ) (r : Tape n) (v : Fin n) : Groups n :=
  Finset.univ.filter fun i ↦ v.val < j ∧ i ≠ v ∧ r v i = true

@[simp] theorem outside (j : ℕ) (r : Tape n) (v : Fin n) : v ∉ active j r v := by
  simp [active]

variable (j : ℕ) (r : Tape n)

def tag (c : Fin M) := (owner g p c).bind fun v ↦ edge g p (active j r v) v c

def shift (c : Fin M) : Fin n → ZMod q :=
  match owner g p c with
  | none => 0
  | some v => tweak v (r v v) (tag g p j r c)

def addend (c : Fin M) : ZMod q :=
  match owner g p c with
  | none => 0
  | some v => constant (r v v) (tag g p j r c)

def target (s : Bits n) (c : Fin M) : ZMod q :=
  match owner g p c with
  | none => signal g p s ∅ c
  | some v => signal g p s (enlarge (active j r v) v s (r v v)) c

local notation "E" => tag g p j r

theorem equation (s : Bits n) (c : Fin M) :
    reflect (E c) (signal g p s ∅ c) + addend g p j r c -
      dotProduct (binaryEmbed s) (shift g p j r c) = target g p j r s c := by
  cases h : owner g p c with
  | none => simp [target, shift, addend, tag, h, reflect]
  | some v =>
    have he := Flip.phase g p (active j r v) v (outside j r v) s (r v v) c
    rw [clean g p s c v h _ (outside j r v)] at he
    simpa [target, shift, addend, tag, h] using he

def action (X : Raw) : Raw :=
  (fun i c ↦ reflect (E c) (X.1 i c) + shift g p j r c i,
   fun c ↦ reflect (E c) (X.2 c) + addend g p j r c)

def change (A : Masks q n M) : Masks q n M :=
  fun i c ↦ reflect (E c) (A i c) + shift g p j r c i

theorem twice : Function.Involutive (change g p j r) := by
  intro A
  ext i c
  simp only [change]
  cases h : owner g p c with
  | none => simp [shift, tag, h, reflect]
  | some v =>
    simp only [shift, h]
    cases E c <;> simp [reflect, tweak]; abel

def view (D : Observer g n p) (s : Bits n) (X : Raw) :=
  liftObserver g n p D (X.1, X.2 + target g p j r s)

theorem transform (s : Bits n) (A : Masks q n M) (f : Fin M → ZMod q) :
    action g p j r (rows g p ∅ s A f) =
      (change g p j r A, vecMul (binaryEmbed s) (change g p j r A) +
        (fun c ↦ reflect (E c) (f c)) + target g p j r s) := by
  refine Prod.ext rfl ?_
  funext c
  simp only [action, rows, Pi.add_apply]
  rw [← equation g p j r s c]
  simp only [vecMul, change, dotProduct, mul_add, Finset.sum_add_distrib]
  unfold reflect
  split
  · simp only [mul_neg, Finset.sum_neg_distrib]
    abel
  · abel

variable (R : ℕ) (D : Observer g n p)
local notation "U" => UniformInterval.draw q R

def test (X : Raw) := liftObserver g n p D (action g p j r X)

theorem law (s : Bits n) :
    evalDist (experiment g p ∅ R s >>= test g p j r D) =
      evalDist (Twin.fixed U M s >>= view g p j r D s) := by
  simp only [experiment, test, Twin.fixed, view, bind_assoc, pure_bind]
  let P := (twice g p j r).toPerm
  conv_rhs => rw [← evalDist_bind_bijective_uniform_cross P P.bijective]
  refine evalDist_bind_congr' _ fun A ↦ ?_
  have he : evalDist ((fun f c ↦ reflect (E c) (f c)) <$> ProbComp.sampleIID M U) =
      evalDist (ProbComp.sampleIID M U) := by
    rw [ProbComp.sampleIID, FiniteProduct.map_fin_mOfFn _ _ (fun c ↦ reflect (E c))]
    exact FiniteProduct.evalDist_fin_mOfFn_congr _ _ _ fun c ↦ symmetry R _
  have hr := SharedRandomness.evalDist_bind_eq_of_evalDist_eq he
    (fun f ↦ liftObserver g n p D (P A, vecMul (binaryEmbed s) (P A) + f + target g p j r s))
  simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind] at hr
  simp_rw [transform g p j r]
  exact hr

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Flip.Original
