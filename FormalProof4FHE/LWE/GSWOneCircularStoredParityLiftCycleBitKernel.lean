import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftCycleBitSubset

/-! # Simultaneous restrictions on a successful kernel solver -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open scoped Classical

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "K" => real (native k) N (publicSamples k) (fresh k)
local notation "U" => ideal (native k) N (publicSamples k)
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)

open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
local notation "AType" => Mask k
local notation "Z" => zero (native k) N (publicSamples k) (fresh k)
local notation "noise" => ProbComp.sampleIID M (fresh k)

open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval)
local notation "Q" => StoredParity.signal (native k) (publicSamples k)
local notation "R" => ZMod (modulus k)
local notation "W" => (2 : ZMod (modulus k)) ^ cutoff k


local notation "E" => allBits k
local notation "sig" => Triangle.signal (q := modulus k) 0
local notation "V" => Vertices k
local notation "Piv" => Edges k

local notation "I" => Fin (dimension k)
local notation "entry" => Orbit.scalar (allBits k)

local notation "J" => Triangle.Index (dimension k)


attribute [local instance] dim_ne
local notation "T" => direction k
local notation "nSq" => (dimension k * dimension k : ℕ)

open IntervalCover.Circuit IntervalCover.Circuit.Gates.Validation
open IntervalCover.Circuit.Gates.Decode
variable (D : ViewObserver k)

local notation "μ" => path (direction k) (duration.eval k)
variable (i : Fin (dimension k)) (idx : ∀ j, Fin (dimension j)) (O : ∀ j, ViewObserver j)
    (hl : Hard dimension) (B : Polynomial ℕ) (ho : Small O B)

variable (m : ℕ)
local notation "Arr" => Fin m → Edges k
local notation "ν" => ProbComp.sampleIID m μ

variable (r : ℕ)
local notation "X" => Sample k
local notation "Y" => Edges k
local notation "𝒯" => target k
local notation "LeftFn" => Sample k → Edges k → Fin r → ℝ
local notation "RightFn" => Edges k → Fin r → ℝ

open Tangent.Clique.Direct.Flip.Original (size size_eq)

variable (f : Guess k) (S : Finset (Fin (dimension k)))


def manyBits := 2*k ≤ simpleCount k (r+1) f

theorem choose_model (b : ℕ) (hf : ∀ i, Builds (wires k) {fun v ↦ f v i} b) :
    ∃ (g : Guess k) (a : Finset I), a.Nonempty ∧ 2*k ≤ a.card ∧
      (∀ i, Builds (wires k) {fun v ↦ g v i} b) ∧ FeaturesOn k (r+1) g a ∧
      (1 ≤ k → manyBits k r f → wins k f ≤ partialWin k g a) := by
  by_cases h : 1 ≤ k ∧ manyBits k r f
  · let s := Finset.univ.filter (fun i : I ↦ SimpleBit k (r+1) f i)
    have hs : 2*k ≤ s.card := h.2
    refine ⟨f,s,Finset.card_pos.mp ((by omega : 0 < 2*k).trans_le hs),hs,hf,?_,
      fun _ _ ↦ partial_ge k f s⟩
    intro i hi
    exact (Finset.mem_filter.mp hi).2 i (Finset.mem_singleton_self i)
  refine ⟨fun _ _ ↦ false,Finset.univ,Finset.univ_nonempty,?_,
    fun _ ↦ (Builds.constant _ false).budget (Nat.zero_le _),?_,
    fun hk hm ↦ (h ⟨hk,hm⟩).elim⟩
  · rw [Finset.card_univ,Fintype.card_fin]
    change 2*k ≤ 2 * (k+1)^5 * 1
    have := Nat.le_self_pow (show 5 ≠ 0 by decide) (k+1)
    omega
  intro i _ c
  refine ⟨fun _ _ j ↦ if j = 0 then (if false = c then 1 else 0) else 0,
    fun _ _ ↦ 1,?_⟩
  intro a z w
  simp [dotProduct]

open Filter
variable (F : ∀ j, Guess j) (hf : ∀ j i, Builds (wires j) {fun v ↦ F j v i} (B.eval j))
    (P : Polynomial ℕ)

include hl hf in
theorem many_kernel :
    negligible (fun j ↦ ENNReal.ofReal
      (if manyBits j (P.eval j) (F j) then Rows.kernelScore j (F j) else 0)) := by
  choose G s hn hs hb hm hw using fun j ↦ choose_model j (P.eval j) (F j) _ (hf j)
  have hu := partial_secure hl B G hb (P+1) s hn (Eventually.of_forall hs)
    (by simpa only [Polynomial.eval_add,Polynomial.eval_one] using hm)
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add hu
    DiscreteGaussianTail.half_pow_negligible)
  filter_upwards [eventually_ge_atTop 3] with j hj
  split
  · rename_i h
    rw [← Rows.kernel_score]
    exact ENNReal.ofReal_le_ofReal ((Rows.comparison j hj F).2.trans
      (add_le_add (hw j (by omega) h) le_rfl))
  simp

noncomputable def hardMass (m b : ℕ) :=
  if manyBits k r f then 0 else residualMass k f m b

include hl hf in
theorem hard_iff (R' Q' : Polynomial ℕ) :
    negligible (fun j ↦ ENNReal.ofReal (Rows.score j (F j))) ↔
    negligible (fun j ↦ ENNReal.ofReal
      (hardMass j (P.eval j) (F j) (Q'.eval j + 1) (R'.eval j))) := by
  rw [residual_iff hl B F hf R' Q']
  constructor
  · intro h
    refine negligible_of_le ?_ h
    intro j
    unfold hardMass
    split <;> simp
  intro h
  refine negligible_of_le ?_ (negligible_ofReal_add h (many_kernel hl B F hf P))
  intro j
  unfold hardMass
  rw [← Rows.kernel_score]
  split
  · rw [zero_add]
    exact ENNReal.ofReal_le_ofReal (residual_bounds j (F j) _ _ (Nat.succ_pos _)).1
  rw [add_zero]

theorem kernel_obstruction (failure : ¬Circular) :
    ¬Hard dimension ∨
      ∃ (B' : Polynomial ℕ) (G : ∀ j, Guess j),
        (∀ j i, Builds (wires j) {fun v ↦ G j v i} (B'.eval j)) ∧
        ∀ P' R' Q' : Polynomial ℕ, ¬negligible (fun j ↦ ENNReal.ofReal
          (hardMass j (P'.eval j) (G j) (Q'.eval j + 1) (R'.eval j))) := by
  by_cases hard : Hard dimension
  · right
    have hn := mt (Rows.circular_iff_prefix hard).mpr failure
    push Not at hn
    obtain ⟨p,g,hg,hu⟩ := hn
    exact ⟨p,g,hg,fun p' r' q' h ↦ hu ((hard_iff hard p g hg p' r' q').mpr h)⟩
  exact Or.inl hard

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
