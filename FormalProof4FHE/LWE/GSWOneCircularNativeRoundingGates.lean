import FormalProof4FHE.LWE.GSWOneCircularNativeRoundingPrefix

/-! # Decision security of deterministically rounded samples -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeRounding
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open StoredParity.Circuit.Correction (Batch)
open StoredParity.Circuit.Correction.Affine (Secret)
open StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
open IntervalCover.Circuit.Gates.Decode (unpack)
open Extrapolate (score)
open Sketch (accept)

variable (k : ℕ)
local notation "N" => dimension k
local notation "D" => radixSize k
local notation "SmallBatch" => BatchTranscript (ZMod (radixSize k)) (dimension k) (count k)
local notation "w" => (width k - GSWOneCircular.cutoff k)
local notation "src" => batch (radixSize k) (dimension k) (count k) w
local notation "Fn" => BatchTranscript (ZMod (radixSize k)) (dimension k) (count k) → Bool
local notation "pivot" => Fin (dimension k)
local notation "Rate" => ((SmallBatch) → Bool) → (Secret k) → ℝ

open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open IntervalCover.Circuit.Gates.Elimination
local notation "arith" => (scaleCost w + adder w)

theorem prepare (P : Polynomial ℕ) (f : Fn) (hf : Builds (wires k) {f} (P.eval k))
    (T : (SmallBatch) → SmallBatch) (ht : BatchSize (src) w T arith) :
    Builds (wires k) {f ∘ T} ((roundPoly + P).eval k) := by
  have h := hf.subst T
  unfold pull at h
  rw [Set.image_singleton] at h
  rw [Polynomial.eval_add]
  exact ((bundle ht).series h).budget (Nat.add_le_add (round_poly k) le_rfl)

theorem translate (P : Polynomial ℕ) (f : Fn) (hf : Builds (wires k) {f} (P.eval k))
    (z : SmallBatch) : Builds (wires k) {add k f z} ((roundPoly + P).eval k) := by
  apply prepare k P f hf (fun X ↦ X + z)
  have hq : D = 2^w := rfl
  have ht : BatchSize (src) w (fun X ↦ X) 0 := input
  constructor
  · intro l j
    exact (plus hq (ht.mask l j) (constant (z.1 l j))).budget (by omega)
  intro j
  exact (plus hq (ht.body j) (constant (z.2 j))).budget (by omega)

noncomputable def cost (P : Polynomial ℕ) := roundPoly + (roundPoly + P)

theorem focus_block (L : Rate) (h : Selects k L) (f : Fn) (i : pivot) :
    ∃ z, |block k L f i| ≤ |𝔼 s, L (add k f z) s| :=
  focus k L h (target k i) (Finset.Iic i) f

theorem to_compact (hk : 1 ≤ k) (P : Polynomial ℕ) (f : Fn)
    (hf : Builds (wires k) {f} (P.eval k)) :
    ∃ g, Builds (wires k) {g} ((cost P).eval k) ∧
      |difference k f| ≤ (1 / 2 : ℝ)^k + (N:ℝ) * |gap k g| := by
  obtain ⟨i,hi⟩ := pivot_bound k (response k) f (bound_response k f _)
  let u := f ∘ undither k i
  have he : block k (response k) f i = block k (compact k) u i := by
    apply Finset.expect_congr rfl
    intro s _
    by_cases hs : First k i s
    · rw [ite_eq_left hs,ite_eq_left hs,response_down k hk f s i (hit k hs)]
    rw [ite_eq_right hs,ite_eq_right hs]
  obtain ⟨z,hz⟩ := focus_block k _ (compact_selects k) u i
  refine ⟨_,translate k (roundPoly + P) u (prepare k P f hf _ (undither_gates k i)) z, ?_⟩
  rw [he] at hi
  exact hi.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hz (by positivity)))

theorem to_grid (hk : 1 ≤ k) (P : Polynomial ℕ) (f : Fn)
    (hf : Builds (wires k) {f} (P.eval k)) :
    ∃ g, Builds (wires k) {g} ((cost P).eval k) ∧
      |gap k f| ≤ (1 / 2 : ℝ)^k + (N:ℝ) * |difference k g| := by
  obtain ⟨i,hi⟩ := pivot_bound k (compact k) f (bound_compact k f _)
  let u := fun z ↦ f ∘ dither k i z
  have he : block k (compact k) f i = 𝔼 z, block k (response k) (u z) i := by
    unfold block
    conv_rhs => rw [Finset.expect_comm]
    apply Finset.expect_congr rfl
    intro s _
    by_cases hs : First k i s
    · simp only [ite_eq_left hs,u,response_up k hk f s i (hit k hs)]
    simp [hs]
  obtain ⟨z,hz⟩ := NativeRounding.fix (fun z ↦ block k (response k) (u z) i)
  obtain ⟨a,ha⟩ := focus_block k _ (response_selects k hk) (u z) i
  refine ⟨_,translate k (roundPoly + P) (u z)
    (prepare k P f hf _ (dither_gates k i z)) a, ?_⟩
  rw [he] at hi
  exact hi.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hz.trans ha) (by positivity)))

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open Tangent.Clique.Direct.Flip.Original (size size_eq)

theorem transfer (L T : ∀ i, (Input i → Bool) → ℝ)
    (h : ∀ i, 1 ≤ i → ∀ P : Polynomial ℕ, ∀ f : Input i → Bool,
      Builds (wires i) {f} (P.eval i) →
      ∃ g, Builds (wires i) {g} ((cost P).eval i) ∧
        |L i f| ≤ (1 / 2 : ℝ)^i + (dimension i : ℝ) * |T i g|) (ht : Secure T) : Secure L := by
  intro P f hf
  have pick (i : ℕ) : ∃ g, Builds (wires i) {g} ((cost P).eval i) ∧
      (1 ≤ i → |L i (f i)| ≤ (1 / 2 : ℝ)^i + (dimension i : ℝ) * |T i g|) := by
    by_cases hi : 1 ≤ i
    · obtain ⟨g,hg,he⟩ := h i hi P (f i) (hf i)
      exact ⟨g,hg,fun _ ↦ he⟩
    exact ⟨fun _ ↦ false,(Builds.constant _ false).budget (Nat.zero_le _),
      fun h1 ↦ (hi h1).elim⟩
  choose g hg he using pick
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add
    DiscreteGaussianTail.half_pow_negligible (scaled size (ht (cost P) g hg)))
  filter_upwards [eventually_ge_atTop 1] with i hi
  rw [size_eq]
  exact ENNReal.ofReal_le_ofReal (he i hi)

theorem rounded_iff : Secure gap ↔ Secure difference :=
  ⟨transfer difference gap to_compact,transfer gap difference to_grid⟩

theorem circular_iff (hl : Hard dimension) : Circular ↔ Secure difference :=
  (compact_iff hl).trans rounded_iff

end FormalProof4FHE.LWE.GSWOneCircular.NativeRounding
