import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftSurvival
import FormalProof4FHE.LWE.GSWOneCircularOrbitFamily

/-! # Native binary LWE controls survival without assuming hardness for the lifted solver -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open scoped Classical

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "K" => real (native k) N (publicSamples k) (fresh k)
local notation "U" => ideal (native k) N (publicSamples k)
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)

open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit (Hard Builds)

def allBits : Fin N ⊕ Fin 0 ≃ Fin N where
  toFun := Sum.elim id Fin.elim0
  invFun := Sum.inl
  left_inv x := by rcases x with a|a; rfl; exact Fin.elim0 a
  right_inv _ := rfl

local notation "Z" => Orbit.Pivots (modulus k) N
local notation "E" => allBits k
local notation "hg" => Orbit.levels k
local notation "spread" => Orbit.spread (allBits k) (native k) (publicSamples k)

theorem cross_eq (s : Secret k) :
    cross k s = spread (Triangle.signal 0 s) := by
  rw [Orbit.phase]
  rfl

def offset (z : Z) : Batch k := ((genuine k).1,spread z)

def affineBatch (x : Sample k) := x.2 + applyShift k (genuine k) x.1

theorem replace_eq (x : Sample k) (z : Z) :
    patched k E hg (save (x.2 + actual k x))
      (Orbit.extract E (native k) (publicSamples k) hg (affineBatch k x).2 + z) =
      save (x.2 + applyShift k (offset k z) x.1) := by
  have hh : x.2 + actual k x = affineBatch k x + (0,spread (Triangle.signal 0 x.1)) := by
    rw [split_signal,← add_assoc,cross_eq]; rfl
  have hi : ∀ w : Z, Orbit.complete E (native k) (publicSamples k) hg
      (affineBatch k x + (0,spread (Triangle.signal 0 x.1))) w =
      Orbit.complete E (native k) (publicSamples k) hg (affineBatch k x) w := by
    intro w
    simp only [Orbit.complete,Prod.fst_add,Prod.snd_add,add_zero,Orbit.invariant]
  simp only [patched,raw,readView_storeTranscript,hh,hi,Orbit.translation]
  simp only [affineBatch,applyShift,genuine,offset,Prod.mk_add_mk,add_zero,add_assoc]

def withPivot (f : Guess k) (z : Z) : Guess k :=
  fun v ↦ f (patched k E hg v z)

theorem average (f : Guess k) :
    expectation ($ᵗ Z) (fun z ↦ wins k (withPivot k f z)) =
      expectation ($ᵗ Z) (fun z ↦ expectation (source k)
        (fun x ↦ response k f x (offset k z))) := by
  have he (z : Z) : wins k (withPivot k f z) =
      expectation (source k) (fun x ↦ reward k (withPivot k f z) x (actual k x)) := by
    let G : ∀ j, Guess j := Function.update (fun _ _ _ ↦ false) k (withPivot k f z)
    simpa only [G,Function.update_self] using Correction.diagonal G k
  simp_rw [he]
  rw [Public.swap,Public.swap ($ᵗ Z) (source k) (fun z x ↦ response k f x (offset k z))]
  apply congrArg (expectation _)
  funext x
  rw [SquaredBias.expectation_uniform_eq_sum_div,SquaredBias.expectation_uniform_eq_sum_div]
  refine congrArg (fun t : ℝ ↦ t / _) ?_
  symm
  refine Fintype.sum_equiv (Equiv.addLeft
    (Orbit.extract E (native k) (publicSamples k) hg (affineBatch k x).2)) _ _ fun z ↦ ?_
  simp only [response,reward,withPivot,Equiv.coe_addLeft,replace_eq]

theorem native_bound (hk : 3 ≤ k) (f : Guess k) {ε : ℝ}
    (hu : ∀ z, expectation (source k) (fun x ↦ response k f x z) ≤ ε) :
    success k E hg (propose k f) ≤ ε + (1/2:ℝ)^k := by
  rw [score_eq]
  unfold fraction
  rw [Public.swap]
  have h (z : Z) : expectation K (fun v ↦ passes k E hg f v z) ≤
      wins k (withPivot k f z) + (1/2:ℝ)^k := by
    let G : ∀ j, Guess j := Function.update (fun _ _ _ ↦ false) k (withPivot k f z)
    have hc := (Rows.comparison k hk G).2
    simp only [G,Function.update_self] at hc
    exact hc
  apply (Span.mono_E _ h).trans
  rw [expectation_add,expectation_const,average]
  apply add_le_add_left
  rw [← expectation_const ($ᵗ Z) ε]
  exact Span.mono_E _ fun z ↦ hu (offset k z)

variable (F : ∀ j, Guess j) (hl : Hard dimension) (P : Polynomial ℕ)
    (hf : ∀ j i, Builds (wires j) {fun v ↦ F j v i} (P.eval j))

include hl hf in
theorem native_secure :
    negligible (fun j ↦ ENNReal.ofReal
      (success j (allBits j) (Orbit.levels j) (propose j (F j)))) := by
  obtain ⟨ε,he,hu⟩ := uniform_affine F hl hf
  refine negligible_of_eventuallyLE ?_
    (negligible_ofReal_add he DiscreteGaussianTail.half_pow_negligible)
  filter_upwards [Filter.eventually_ge_atTop 3] with j hj
  exact ENNReal.ofReal_le_ofReal (native_bound j hj (F j) (hu j))

include hl hf in
theorem scaled (L : Polynomial ℕ) :
    negligible (fun j ↦ ENNReal.ofReal
      (((L.eval j : ℕ) : ℝ) * success j (allBits j) (Orbit.levels j) (propose j (F j)))) := by
  refine negligible_of_le ?_ (negligible_polynomial_mul (native_secure F hl P hf) L)
  intro j
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]

def Remaining : Prop :=
  ∀ (B : Polynomial ℕ) (G : ∀ j, Guess j),
    (∀ j i, Builds (wires j) {fun v ↦ G j v i} (B.eval j)) →
    ∃ L : Polynomial ℕ, negligible (fun j ↦ ENNReal.ofReal
      (residual j (allBits j) (Orbit.levels j) (G j) (L.eval j)))

include hl in
theorem circular_iff : Circular ↔ Remaining := by
  rw [Rows.circular_iff_prefix hl]
  constructor
  · intro hs B G h
    refine ⟨1,negligible_of_le ?_ (hs B G h)⟩
    intro j
    exact ENNReal.ofReal_le_ofReal (sandwich j _ _ _ _).1
  intro hs B G h
  obtain ⟨L,hL⟩ := hs B G h
  refine negligible_of_le ?_ (negligible_ofReal_add hL (scaled G hl B h L))
  intro j
  exact ENNReal.ofReal_le_ofReal (sandwich j _ _ _ _).2

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full
