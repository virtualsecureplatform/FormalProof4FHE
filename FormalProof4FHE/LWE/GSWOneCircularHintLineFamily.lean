import FormalProof4FHE.LWE.GSWOneCircularHintLine

/-! # Shared-scalar simulation at the reusable interval parameters -/

open OracleComp
open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.Hint.Line
open IntervalCover GSWSampling GSWStoredSecurityView Prediction Reduction WeakCompiler BoundedMoment
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters Product
open LatticeCrypto GSWSelfKey

variable {r : ℕ → ℕ} (H G : ∀ k, Builder (modulus k) (dimension k) (r k)) (L : ℕ → ℕ)

def tickets (L : ℕ → ℕ) (k : ℕ) := 2*(L k+1)*factorBits k^4

abbrev Grid (L : ℕ → ℕ) (k : ℕ) := Fin (tickets L k).succ

def build (k : ℕ) (b : Grid L k) :=
  along (H k) (G k) (b.val * step (precision k) (L k))

def family (k : ℕ) (b : Grid L k) : Plan k (r k) :=
  compiler (native k) (publicSamples k) (levelAt k) (build H G L k b)

def fitsLine (k : ℕ) (x : (Fin (dimension k) → Bool) ×
    BatchTranscript (ZMod (modulus k)) (dimension k) (r k)) :=
  let s := binaryEmbed (R := ZMod (modulus k)) x.1
  ∃ z : ℕ, z < modulus k ∧ ∀ i j, i ≠ j →
    (centeredRepr (value s (G k x.2 i j))).natAbs ≤ L k ∧
    2 * (centeredRepr (value s (H k x.2 i j) + 2^levelAt k * s i * s j +
      (z : ZMod (modulus k)) * value s (G k x.2 i j))).natAbs ≤ precision k

noncomputable def chance (k : ℕ) :=
  Pr[fitsLine H G L k | Pair.instanceDraw (dimension k) (r k) (narrow k)].toReal

theorem success_le (k : ℕ) (hk : Ready k) :
    chance H G L k ≤ mass (r := r) (I := Grid L) (family H G L) k := by
  let S := tapes (narrow k) (dimension k) (r k) (count k)
  let B := fun b ↦ miss (native k) (publicSamples k) (levelAt k) (build H G L k b) (precision k)
  have hu : Pr[fun t ↦ ∃ b, ¬ B b t | S].toReal ≤
      mass (r := r) (I := Grid L) (family H G L) k := by
    refine (Hint.union S B).trans (Finset.sum_le_sum fun b _ ↦ ?_)
    exact sub_le_sub_left (ENNReal.toReal_mono probEvent_ne_top
      (failure_le (native k) (publicSamples k) (levelAt k) (build H G L k b) (precision k)
        (narrowPrecision k) rfl (stretch hk) (narrow k) (narrow_support_bound k))) _
  have hh := probEvent_congr' (p := fitsLine H G L k) (q := fitsLine H G L k) (fun _ _ ↦ Iff.rfl)
    (Pair.project_law (Equiv.refl (Fin (dimension k))) (narrow k) (r k) (count k))
  rw [probEvent_map] at hh
  unfold chance
  rw [← hh]
  refine le_trans (ENNReal.toReal_mono probEvent_ne_top ?_) hu
  apply probEvent_mono
  intro t _ hs
  change fitsLine H G L k (t.1,t.2.1) at hs
  obtain ⟨z,hz,h⟩ := hs
  obtain ⟨b,hb,hd⟩ := cover (L := L k) (accuracy hk).ge z hz
  refine ⟨b, ?_⟩
  rintro ⟨i,j,hij,hf⟩
  obtain ⟨hg,ha⟩ := h i j hij
  unfold build at hf
  rw [along_value, add_right_comm] at hf
  exact Nat.not_lt_of_ge (move _ _ hb hd hg ha) hf

noncomputable def price (Q : Polynomial ℕ) := 2*(Q+1)*(2*poly)^4+1

theorem size_le (Q : Polynomial ℕ) (k : ℕ) (h : L k ≤ Q.eval k) :
    Fintype.card (Grid L k) ≤ (price Q).eval k := by
  rw [Fintype.card_fin]
  simp only [price,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_one,
    Polynomial.eval_pow,Polynomial.eval_ofNat]
  unfold tickets
  rw [Nat.succ_eq_add_one]
  have := (factor_bounds k).2
  gcongr

scoped instance (k : ℕ) : SampleableType (Grid L k) :=
  (fun n : ℕ ↦ (inferInstance : SampleableType (Fin n.succ))) (tickets L k)

scoped instance (k : ℕ) : Nonempty (Grid L k) := ⟨⟨0, Nat.succ_pos _⟩⟩

theorem circular_of_line (P Q : Polynomial ℕ) (D : ∀ k, ViewObserver k)
    (hl : ∀ᶠ k in Filter.atTop, L k ≤ Q.eval k)
    (hp : ∀ᶠ k in Filter.atTop, 1 ≤ ((P.eval k:ℕ):ℝ) * chance H G L k)
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroGap D k)))
    (hc : ∀ j, negligible (fun k ↦ ENNReal.ofReal
      (Hint.gap (r := r) (I := Grid L) (family H G L) (candidate D j) k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (noise k) (D k))) := by
  refine Hint.circular (r := r) (I := Grid L) (family H G L) (price Q * P) D ?_ hz hc
  filter_upwards [hl,hp,eventually_ready] with k h hk ht
  have hs := hk.trans (mul_le_mul_of_nonneg_left (success_le H G L k ht) (Nat.cast_nonneg _))
  have hb := size_le L Q k h
  rw [Polynomial.eval_mul, Nat.cast_mul, mul_assoc]
  exact le_trans (Nat.cast_le.mpr hb) (le_mul_of_one_le_right (Nat.cast_nonneg _) hs)

end FormalProof4FHE.LWE.GSWOneCircular.Hint.Line
