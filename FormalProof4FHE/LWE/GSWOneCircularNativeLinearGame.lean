import FormalProof4FHE.LWE.GSWOneCircularNativeLinearMask

/-! # Security of rounded affine responses with secret-dependent labels -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeLinear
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
open NativeRounding

/-! ## A secret-dependent choice of affine shift and test -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Secret k
local notation "SmallBatch" => BatchTranscript (ZMod (radixSize k)) (dimension k) (count k)
local notation "Fn" => BatchTranscript (ZMod (radixSize k)) (dimension k) (count k) → Bool

variable {L : Type} [Fintype L]

local notation "Data" => NativeRounding.Input k

def Plan (P : Polynomial ℕ) (δ : ℝ) : Prop :=
  ∀ (L : Type) [Fintype L], 2 * Fintype.card L ≤ NativeHints.budget k →
    ∀ (a : Ks → L) (z : L → Data) (f : L → Data → Bool),
      (∀ l, Builds (NativeRounding.wires k) {f l} (P.eval k)) →
      (𝔼 s, |noisy k (f (a s)) s (z (a s))|) ≤ δ

theorem noise_bound (hl : Hard dimension) (P : Polynomial ℕ) :
    ∃ δ : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (δ i)) ∧
      ∀ᶠ i in atTop, Plan i P (δ i) := by
  obtain ⟨ε,hε,hn⟩ := NativeHints.stored_bound hl P
  refine ⟨_,negligible_ofReal_add hε (negligible_ofReal_add error_small slack_small),?_⟩
  filter_upwards [hn] with i hi
  intro T hT ht a z f hf
  let d : T → ViewObserver i := fun t x ↦ pure (f t (readSmall i x))
  have hd (t) : Mixture (StoredParity.Circuit.wires i) (d t) (P.eval i) := by
    refine ⟨Unit,inferInstance,fun _ ↦ 1,fun _ ↦ f t ∘ readSmall i,fun _ ↦ zero_le_one,
      by simp,fun _ ↦ read_gates i _ (hf t),fun x ↦ ?_⟩
    simp [d]
  have he := hi T ht a (fun l ↦ liftSmall i (z l)) d hd
  let B := NativeRounding.error i + slack i
  calc
    _ ≤ 𝔼 s, (|original i (f (a s)) s (z (a s))| + B) := by
      apply Finset.expect_le_expect
      intro s _
      exact (by_gap _ _).trans (add_le_add le_rfl (linear_cost i _ _ _))
    _ ≤ _ := by
      rw [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty]
      exact add_le_add he le_rfl

theorem bound_affine (f : Fn) (s : Ks) (z : SmallBatch) : |affine k f s z| ≤ 1 :=
  NativeRounding.dist_le (within (fun _ ↦ yes_range _))
    (within fun _ ↦ within fun _ ↦ yes_range _)

theorem finite (hk : 1 ≤ k) (P : Polynomial ℕ) {δ : ℝ}
    (hp : Plan k (roundPoly+P) δ) (ht : 2 * Fintype.card L ≤ NativeHints.budget k)
    (a : Ks → L) (z : L → Data) (f : L → Data → Bool)
    (hf : ∀ l, Builds (NativeRounding.wires k) {f l} (P.eval k)) :
    (𝔼 s, |affine k (f (a s)) s (z (a s))|) ≤ (1/2:ℝ)^k + (N:ℝ) * δ := by
  let p := fun s ↦ |affine k (f (a s)) s (z (a s))|
  let q := fun i s ↦ |noisy k (f (a s) ∘ undither k i) s (z (a s))|
  obtain ⟨i,hi⟩ := nonzero_average k p q (fun _ ↦ bound_affine k _ _ _)
    (fun _ _ ↦ abs_nonneg _) (fun s i h ↦ by simp only [p,q,round k hk _ s i h,le_refl])
  rw [avg,avg] at hi
  refine hi.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  exact hp L ht a z (fun l ↦ f l ∘ undither k i)
    (fun l ↦ prepare k P _ (hf l) _ (undither_gates k i))

end

/-! ## Replacing the uniform reference by rounded linear responses -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "Ks" => Secret k
local notation "sMask" => Matrix (Fin N) (Fin M) (ZMod (radixSize k))
local notation "Fn" => BatchTranscript (ZMod (radixSize k)) (dimension k) (count k) → Bool

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open Tangent.Clique.Direct.Flip.Original (size size_eq)

theorem labeled (hl : Hard dimension) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (L : Type) [Fintype L], 2 * Fintype.card L ≤ NativeHints.budget i →
        ∀ (a : Secret i → L) (z : L → NativeRounding.Input i)
          (f : L → NativeRounding.Input i → Bool),
          (∀ l, Builds (NativeRounding.wires i) {f l} (P.eval i)) →
          (𝔼 s, |affine i (f (a s)) s (z (a s))|) ≤ ε i := by
  obtain ⟨δ,hδ,hp⟩ := noise_bound hl (roundPoly + P)
  refine ⟨_,negligible_ofReal_add DiscreteGaussianTail.half_pow_negligible (scaled size hδ),?_⟩
  filter_upwards [eventually_ge_atTop 1,hp] with i hi hi'
  intro L hL
  rw [size_eq]
  exact finite i hi P hi'

noncomputable def linear (f : Fn) := 𝔼 s, affine k f s 0

noncomputable def contrast (f : Fn) := difference k f - linear k f

theorem contrast_eq (f : Fn) :
    contrast k f = (𝔼 s, 𝔼 A, yes (f (roundedKey k s A))) -
      𝔼 s : Ks, 𝔼 A : sMask, yes (f (A,gridBody k (binaryEmbed s ᵥ* A))) := by
  simp only [contrast,difference,response,linear,affine,Prod.fst_zero,Prod.snd_zero,
    add_zero,Finset.expect_sub_distrib,sub_sub_sub_cancel_right]

theorem ordinary (hl : Hard dimension) : Secure linear := by
  intro P f hf
  obtain ⟨ε,hε,ha⟩ := labeled hl P
  refine negligible_of_eventuallyLE ?_ hε
  filter_upwards [ha,HelperEntropy.space] with i hi hs
  have hm : 2 * Fintype.card Unit ≤ NativeHints.budget i := by
    rw [Fintype.card_unit,mul_one,NativeHints.budget]
    have hp : 1 ≤ HelperEntropy.remaining i :=
      le_trans (by exact Nat.one_le_pow _ _ (by omega)) hs
    simpa using (pow_le_pow_right₀ (by norm_num : (1:ℕ) ≤ 2) hp)
  apply ENNReal.ofReal_le_ofReal
  exact (Finset.abs_expect_le _ _).trans (hi Unit hm (fun _ ↦ ()) (fun _ ↦ 0)
    (fun _ ↦ f i) (fun _ ↦ hf i))

theorem circular_iff (hl : Hard dimension) : Circular ↔ Secure contrast := by
  rw [NativeRounding.circular_iff hl]
  constructor
  · intro h P f hf
    refine negligible_of_le ?_ (negligible_ofReal_add (h P f hf) (ordinary hl P f hf))
    exact fun i ↦ ENNReal.ofReal_le_ofReal (abs_sub _ _)
  intro h P f hf
  refine negligible_of_le ?_ (negligible_ofReal_add (h P f hf) (ordinary hl P f hf))
  intro i
  apply ENNReal.ofReal_le_ofReal
  simpa only [contrast,sub_add_cancel] using abs_add_le (contrast i (f i)) (linear i (f i))

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeLinear
