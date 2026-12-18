module

public import FormalProof4FHE.TFHE.PBSMass
public import FormalProof4FHE.TFHE.PBSNative

@[expose] public section

/-!
# Transferring a certificate to independent error words

A sampler may generate torus words directly. Only the per-word
distributions and independence have to match. Secrets and masks may
come from an arbitrary independent finite or countable random source.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Words

noncomputable section

abbrev TorusWord (b : ℕ) := Fin (2^b)
abbrev WordTape (p : Params) := (k : Slot p) → TorusWord (precision p k)

variable {p : Params}

def toWord (b : ℕ) (x : ℝ) : TorusWord b :=
  (BitVec.ofInt b (sampleWord b x)).toFin

theorem word_value (b : ℕ) (x : ℝ) : ((toWord b x).val:ℤ) = sampleWord b x := by
  change ((BitVec.ofInt b (sampleWord b x)).toNat:ℤ) = _
  rw [Native.unsigned,sampleWord,Int.emod_emod]

theorem toWord_measurable (b : ℕ) : Measurable (toWord b) :=
  (measurable_of_countable (fun n : ℤ => (BitVec.ofInt b n).toFin)).comp (sampleWord_measurable b)

def toWords (x : Tape p) : WordTape p := fun k => toWord _ (x k)

theorem toWords_measurable (p : Params) : Measurable (toWords (p := p)) :=
  Measurable.of_eval fun k => (toWord_measurable _).comp (measurable_pi_apply k)

def values (w : WordTape p) : Errors p := fun k => (w k).val

theorem values_eq (x : Tape p) : values (toWords x) = words x :=
  funext fun _ => word_value _ _

/-- The magnitude table has the advertised word probabilities even
when two different signed lifts have the same low bits. -/
def massWords (b : ℕ) (xs : List ℕ) : Measure (TorusWord b) :=
  (2 * (xs.sum:ℝ≥0∞))⁻¹ • ∑ i : Fin xs.length,
    (xs.get i:ℝ≥0∞) • (Measure.dirac (BitVec.ofInt b i.val).toFin +
      Measure.dirac (BitVec.ofInt b (-(i.val:ℤ))).toFin)

theorem grid_word (i : ℤ) (b : ℕ) :
    toWord b ((i:ℝ)/2^b) = (BitVec.ofInt b i).toFin := by
  have hq : quantize b ((i:ℝ)/2^b) = (i:ℝ)/2^b := by
    by_cases h : 0 ≤ i
    · rw [← Int.toNat_of_nonneg h, Int.cast_natCast, Mass.on_grid]
    have he : i = -((-i).toNat:ℤ) := by omega
    conv_lhs => rw [he,Int.cast_neg,Int.cast_natCast,neg_div,quantize_neg,Mass.on_grid]
    rw [← neg_div,← Int.cast_natCast,← Int.cast_neg,← he]
  obtain ⟨j,hj⟩ := sampleWord_phase b ((i:ℝ)/2^b)
  rw [hq] at hj
  have he : i = sampleWord b ((i:ℝ)/2^b) + j*2^b := by
    field_simp at hj
    rw [mul_comm j]
    exact_mod_cast hj
  apply Fin.ext
  change (BitVec.ofInt b _).toNat = (BitVec.ofInt b i).toNat
  rw [BitVec.toNat_ofInt,BitVec.toNat_ofInt]
  conv_rhs => rw [he]
  push_cast
  rw [Int.add_mul_emod_self_right]

theorem mass_word_law (b : ℕ) (xs : List ℕ) :
    (Mass.law b xs).map (toWord b) = massWords b xs := by
  have hm := toWord_measurable b
  rw [Mass.law, Measure.map_smul _ hm.aemeasurable,
    Measure.map_finset_sum hm.aemeasurable, massWords]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have hp := grid_word (i.val:ℤ) b
  have hn := grid_word (-(i.val:ℤ)) b
  rw [Int.cast_natCast] at hp
  rw [Int.cast_neg, Int.cast_natCast, neg_div] at hn
  simp only [Mass.atom, Measure.map_smul _ hm.aemeasurable, Measure.map_add _ _ hm,
    Measure.map_dirac, hp, hn]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {ν : Measure ℝ} {rows : RowLaws p}

def wordLaw (ν : Measure ℝ) (rows : RowLaws p) (k : Slot p) : Measure (TorusWord (precision p k)) :=
  (coordinateLaw p ν rows k).map (toWord (precision p k))

/-- The sampler contract is entirely about words and their joint independence.
The input slot can be the word produced by a combination of two ciphertexts. -/
structure WordSource (μ : Measure Ω) (ν : Measure ℝ) (rows : RowLaws p) where
  draw : Ω → WordTape p
  law : ∀ k, HasLaw (fun ω => draw ω k) (wordLaw ν rows k) μ
  independent : iIndepFun (fun k ω => draw ω k) μ

variable [IsProbabilityMeasure ν]

theorem toWords_law (ν : Measure ℝ) [IsProbabilityMeasure ν] (rows : RowLaws p) :
    (samplingLaw p ν rows).map toWords = Measure.pi (wordLaw ν rows) :=
  Measure.pi_map_pi (μ := coordinateLaw p ν rows) (f := fun k => toWord (precision p k))
    (fun _ => (toWord_measurable _).aemeasurable)

theorem WordSource.joint (source : WordSource μ ν rows) :
    HasLaw source.draw ((samplingLaw p ν rows).map toWords) μ := by
  have hm (k : Slot p) := (source.law k).aemeasurable
  refine ⟨aemeasurable_pi_iff.mpr hm, ?_⟩
  have h := source.independent.map_fun_eq_pi_map hm
  rw [toWords_law, h]
  exact congrArg Measure.pi (funext fun k => (source.law k).map_eq)

variable {bits : ℕ}

theorem WordSource.bound (source : WordSource μ ν rows)
    (event : Errors p → Prop)
    (h : (samplingLaw p ν rows).real {x | event (words x)} ≤ 1 / 2^bits) :
    μ.real {ω | event (values (source.draw ω))} ≤ 1 / 2^bits := by
  let s := {w : WordTape p | event (values w)}
  have hs : MeasurableSet s := (Set.to_countable _).measurableSet
  have hj := source.joint
  change μ.real (source.draw ⁻¹' s) ≤ _
  rw [measureReal_def, ← Measure.map_apply_of_aemeasurable hj.aemeasurable hs, hj.map_eq,
    Measure.map_apply (toWords_measurable p) hs]
  simpa only [s, Set.preimage_ofPred_eq, values_eq, measureReal_def] using h

/-- Uniformity of masks is unnecessary. Give their independent random
source any countable distribution and decode all secrets and masks from
it together. The fixed-setup bound then holds after averaging. -/
theorem WordSource.randomSetup [IsProbabilityMeasure μ]
    {A : Type*} [Countable A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (source : WordSource μ ν rows) (seed : Ω → A) (hs : AEMeasurable seed μ)
    (hi : IndepFun seed source.draw μ) (setup : A → Setup p)
    (event : Setup p → Errors p → Prop)
    (h : ∀ s, (samplingLaw p ν rows).real {x | event s (words x)} ≤ 1 / 2^bits) :
    μ.real {ω | event (setup (seed ω)) (values (source.draw ω))} ≤ 1 / 2^bits := by
  let bad := {w : A × WordTape p | event (setup w.1) (values w.2)}
  have hb : MeasurableSet bad := (Set.to_countable _).measurableSet
  have hw := source.joint.aemeasurable
  have hp := (indepFun_iff_map_prod_eq_prod_map_map hs hw).mp hi
  have : IsProbabilityMeasure (μ.map seed) := (Measure.isProbabilityMeasure_map_iff hs).mpr inferInstance
  change μ.real ((fun ω => (seed ω, source.draw ω)) ⁻¹' bad) ≤ _
  rw [measureReal_def, ← Measure.map_apply_of_aemeasurable (hs.prodMk hw) hb, hp,
    Measure.prod_apply hb]
  apply ENNReal.toReal_le_of_le_ofReal (by positivity)
  refine le_trans (b := ∫⁻ _ : A, ENNReal.ofReal (1 / 2^bits) ∂μ.map seed) ?_ (by simp)
  apply lintegral_mono
  intro a
  dsimp only
  rw [Measure.map_apply_of_aemeasurable hw (measurable_prodMk_left hb)]
  rw [ENNReal.le_ofReal_iff_toReal_le (by finiteness) (by positivity)]
  simpa only [measureReal_def, bad, Set.preimage_ofPred_eq] using source.bound (event (setup a)) (h _)

end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Words
