import FormalProof4FHE.LWE.GSWOneCircularMaskTransportUpdate

/-! # Independent interval noise after a reversible body-dependent update -/

open OracleComp Matrix
open scoped FormalProof4FHE BigOperators ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Mask.Transport.Update
open Restriction Prediction GSWSelfKey GSWSampling Tangent Extrapolate

variable {q d m : ℕ} [NeZero q] (H : Update q d m)
  (χ : ProbComp (ZMod q)) (R rounds : ℕ)
local notation "X₀" => BatchTranscript (ZMod q) d m
local notation "A₀" => Masks q d m
local notation "V" => (Fin m → ZMod q)
local notation "η" => UniformInterval.sample q R rounds

def offset (a : Bits d) (f : V) (A : A₀) : V :=
  H.signal a f A + f - H.signal a 0 A

def clean (a : Bits d) : ProbComp X₀ := do
  let A ← $ᵗ A₀
  let e ← ProbComp.sampleIID m η
  return (A, vecMul (binaryEmbed a) A + H.signal a 0 A + e)

def Small (E B : ℕ) : Prop :=
  ∀ (a : Bits d) (f : V), (∀ i, (LatticeCrypto.centeredRepr (f i)).natAbs ≤ E) →
    ∀ (A : A₀) j, (LatticeCrypto.centeredRepr (H.offset a f A j)).natAbs ≤ B

theorem distance {E B : ℕ} (h : H.Small E B)
    (hχ : ∀ x ∈ support χ, (LatticeCrypto.centeredRepr x).natAbs ≤ E) (a : Bits d) :
    tvDist (Twin.fixed χ m a >>= (NoiseFlooding.flood η) ∘ H.perm)
      (H.clean R rounds a) ≤ Reduction.loss m R rounds B := by
  unfold tvDist
  rw [H.law χ a (NoiseFlooding.flood η)]
  conv_lhs => arg 2; rw [← SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero
    (ProbComp.sampleIID m χ) (by simp)]
  apply tvDist_bind_left_le_const
  intro f hf
  unfold clean
  apply tvDist_bind_left_le_const'
  intro A
  let y := vecMul (binaryEmbed a) A + H.signal a 0 A
  have he : vecMul (binaryEmbed a) A + H.signal a f A + f = y + H.offset a f A := by
    unfold y offset
    abel
  rw [he]
  have hd := (tvDist_map_le (fun e : V ↦ (A, y + e)) _ _).trans
    (FiniteProduct.tvDist_add_fin_mOfFn_le_sum m η (H.offset a f A))
  simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind] at hd
  simp only [NoiseFlooding.flood, add_assoc y]
  refine hd.trans ?_
  unfold Reduction.loss
  refine le_trans (b := ∑ _ : Fin m, ((B : ℝ) / (2 * R + 1) + 2 * (1 / 2 : ℝ) ^ rounds))
    ?_ (by simp [mul_add])
  refine Finset.sum_le_sum fun i _ ↦ (UniformInterval.sample_shift_le_centered _ _ _ _).trans ?_
  have hb := h a f (fun j ↦ hχ _ (TFHE.Native.KeySwitchRecovery.mem_support_mOfFn_apply
    _ _ f hf j)) A i
  gcongr

theorem copy_small (i : Fin d) (u v : Fin m) (hu : u ≠ v) (E : ℕ) :
    (copyBody (q := q) i u v hu).Small E (E + E) := by
  intro a f hf A j
  by_cases hj : j = v
  · have he : (copyBody i u v hu).offset a f A j =
        f j + binaryEmbed a i * f u := by
      simp only [offset, Pi.sub_apply, Pi.add_apply, copy_signal, hj, ↓reduceIte,
        Pi.zero_apply, add_zero, mul_add]
      abel
    rw [he]
    refine (TFHE.NoiseBounds.centeredRepr_add_natAbs_le _ _).trans (Nat.add_le_add (hf j) ?_)
    have hz : (LatticeCrypto.centeredRepr (0 : ZMod q)).natAbs ≤ E := by
      simpa using (TFHE.NoiseBounds.centeredRepr_natCast_natAbs_le (q := q) 0).trans (Nat.zero_le E)
    cases hi : a i <;> simp [binaryEmbed, hi, hf, hz]
  · simpa [offset, copy_signal, hj] using (hf j).trans (Nat.le_add_right E E)

def noop : Update q d m where
  source := ∅
  shift _ := 0
  reads _ _ _ := rfl
  keeps _ _ _ := ⟨fun _ ↦ rfl, rfl⟩

theorem noop_small (E : ℕ) : (noop (q := q) (d := d) (m := m)).Small E E := by
  intro a f hf A j
  simpa [offset, signal, noop] using hf j

theorem comparison {E B : ℕ} (h : H.Small E B)
    (hχ : ∀ x ∈ support χ, (LatticeCrypto.centeredRepr x).natAbs ≤ E)
    (a : Bits d) (T : X₀ → ProbComp Bool) :
    |score (H.clean R rounds a) T -
      score (Twin.fixed χ m a) ((NoiseFlooding.reduction η T) ∘ H.perm)| ≤
        Reduction.loss m R rounds B := by
  have hd := (abs_probOutput_toReal_sub_le_tvDist _ _).trans
    ((tvDist_bind_right_le T _ _).trans (H.distance χ R rounds h hχ a))
  rw [abs_sub_comm]
  rw [bind_assoc] at hd
  exact hd

theorem baseline {E : ℕ} (hχ : ∀ x ∈ support χ, (LatticeCrypto.centeredRepr x).natAbs ≤ E)
    (a : Bits d) (T : X₀ → ProbComp Bool) :
    |score (Twin.fixed η m a) T - score (Twin.fixed χ m a) (NoiseFlooding.reduction η T)| ≤
      Reduction.loss m R rounds E := by
  simpa [clean, Twin.fixed, signal, noop, perm, Function.comp_def] using
    (noop (m := m)).comparison χ R rounds (noop_small E) hχ a T

end FormalProof4FHE.LWE.GSWOneCircular.Mask.Transport.Update
