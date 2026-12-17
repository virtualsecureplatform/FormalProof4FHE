import FormalProof4FHE.LWE.GSWOneCircularComplement

/-! # Public gadget subtraction and its conditional distribution -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators

namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Complement
open Recycle Restriction GSWSelfKey GSWSampling Prediction Interaction Extrapolate
  GSWStoredSecurityView GSWMixedStoredView

variable {q n d : ℕ} [NeZero q] (χ : ProbComp (ZMod q)) (g : GSWGadget.Parameters q)
  (p : ℕ) (D : Observer g n p)
local notation "M" => errorCount g n p
local notation "Raw" => BatchTranscript (ZMod q) n (errorCount g n p)

open Flip
variable (T : Groups n)

def flag : Fin M → Option (Fin n × ZMod q) :=
  Fin.addCases (fun _ ↦ none) fun k ↦
    let v := (selfKeyPosition n g.levels k).1
    if v ∈ T then some (v,0) else none

local notation "E" => flag g p T

def indicator (T : Groups n) : Bits n := fun i ↦ decide (i ∈ T)

def negateRows (X : Raw) : Raw :=
  (fun i c ↦ reflect (E c) (X.1 i c), fun c ↦ reflect (E c) (X.2 c))

def flipRaw (X : Raw) := negateRows g p T X + stamp g p (indicator T)

def publicMap (X : StoredView g n p) : StoredView g n p :=
  storeTranscript g (flipRaw g p T (readView g (maskingView g X)))

def applyTo (X : StoredView g n p) := D (publicMap g p T X)

omit [NeZero q] in
theorem message (s : Bits n) (c : Fin M) :
    reflect (E c) (jointMessages g s c) + jointMessages g (indicator T) c =
      jointMessages g (guessAt s T) c := by
  refine Fin.addCases (m := p) (n := n * ((n+1)*g.levels)) (fun i ↦ ?_) (fun k ↦ ?_) c
  · simp [flag, jointMessages, reflect]
  cases hs : s (selfKeyPosition n g.levels k).1 <;>
    by_cases ht : (selfKeyPosition n g.levels k).1 ∈ T <;>
    simp [flag, jointMessages, selfKeyMessages, reflect, ht, hs, indicator,
      guessAt, Parity.flipBy, Parity.combine, binaryEmbed]

theorem stamp_eq (s : Bits n) :
    flipRaw g p T (stamp g p s) = stamp g p (guessAt s T) := by
  have he (c : Fin M) (x : ZMod q) : reflect (E c) (jointMessages g s c * x) +
      jointMessages g (indicator T) c * x = jointMessages g (guessAt s T) c * x := by
    rw [← message g p T s c, add_mul]
    unfold reflect
    split <;> simp
  apply Prod.ext
  · ext i c
    change reflect (E c) ((stamp g p s).1 i c) + (stamp g p (indicator T)).1 i c =
      (stamp g p (guessAt s T)).1 i c
    simp only [stamp, maskShift]
    split
    · exact he _ _
    · simp [reflect]
  · funext c
    simp only [flipRaw, negateRows, stamp, Prod.snd_add, Pi.add_apply, bodyShift]
    split
    · exact he _ _
    · simp [reflect]

theorem transform (s : Bits n) (X : Raw) :
    flipRaw g p T (X + stamp g p s) = negateRows g p T X + stamp g p (guessAt s T) := by
  have ha (Y : Raw) : negateRows g p T (X+Y) = negateRows g p T X + negateRows g p T Y := by
    apply Prod.ext
    · ext i c
      change reflect (E c) (X.1 i c + Y.1 i c) = reflect (E c) (X.1 i c) + reflect (E c) (Y.1 i c)
      unfold reflect
      split <;> abel
    · funext c
      simp only [negateRows, Prod.snd_add, Pi.add_apply, reflect]
      split <;> abel
  rw [← stamp_eq, flipRaw, ha, add_assoc]
  rfl

def rowsPerm : Equiv.Perm (Masks q n M) :=
  Function.Involutive.toPerm (f := fun A i c ↦ reflect (E c) (A i c)) (by
    intro A
    ext i c
    simp only [reflect]
    split <;> simp)

omit [NeZero q] in
theorem negate_eq (s : Bits n) (A : Masks q n M) (f : Fin M → ZMod q) :
    negateRows g p T (A, vecMul (binaryEmbed s) A + f) =
      (rowsPerm g p T A, vecMul (binaryEmbed s) (rowsPerm g p T A) +
        fun c ↦ reflect (E c) (f c)) := by
  refine Prod.ext rfl ?_
  funext c
  change reflect (E c) (_ + _) =
    vecMul (binaryEmbed s) (fun i c ↦ reflect (E c) (A i c)) c + _
  simp only [reflect, vecMul, dotProduct]
  split <;> simp [mul_neg, Finset.sum_neg_distrib, add_comm]

variable (R : ℕ)
local notation "U" => UniformInterval.draw q R

theorem law (s : Bits n) :
    evalDist (Twin.fixed U M s >>= mark g p (applyTo g p D T) s) =
      evalDist (Twin.fixed U M s >>= mark g p D (guessAt s T)) := by
  simp only [Twin.fixed, mark, applyTo, liftObserver, bind_assoc, pure_bind,
    readView_storeTranscript, publicMap, transform, negate_eq]
  let P := rowsPerm g p T
  conv_rhs => rw [← evalDist_bind_bijective_uniform_cross P P.bijective]
  refine evalDist_bind_congr' _ fun A ↦ ?_
  have he : evalDist ((fun f c ↦ reflect (E c) (f c)) <$> ProbComp.sampleIID M U) =
      evalDist (ProbComp.sampleIID M U) := by
    rw [ProbComp.sampleIID, FiniteProduct.map_fin_mOfFn _ _ (fun c ↦ reflect (E c))]
    exact FiniteProduct.evalDist_fin_mOfFn_congr _ _ _ fun c ↦ symmetry R _
  have hr := SharedRandomness.evalDist_bind_eq_of_evalDist_eq he
    (fun f ↦ mark g p D (guessAt s T) (P A, vecMul (binaryEmbed s) (P A) + f))
  simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind] at hr
  exact hr

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Complement
