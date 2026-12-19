module
public import FormalProof4FHE.TFHE.PBSAdaptiveBudget
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected
open scoped BigOperators Fin.CommRing
noncomputable section

namespace Triple
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

/-- Keep the blind-rotation rows from r and the switching rows from q. -/
def blend (r q : RowWords) : RowWords
  | .inl a => q (.inl a)
  | .inr a => r (.inr a)

variable (rows : RowLaws stock)
abbrev rowDist := Measure.pi (rowLaw rows)

theorem blend_law :
    MeasurePreserving (fun z : RowWords × RowWords => blend z.1 z.2)
      ((rowDist rows).prod (rowDist rows)) (rowDist rows) := by
  let p : RowSlot → Prop := fun i => i.isRight = true
  let e := MeasurableEquiv.piEquivPiSubtypeProd
    (fun i : RowSlot => TorusWord (precision stock (some i))) p
  have h := measurePreserving_piEquivPiSubtypeProd (rowLaw rows) p
  have hl := measurePreserving_fst.comp h
  have hr := measurePreserving_snd.comp h
  have he : (fun z : RowWords × RowWords => blend z.1 z.2) =
      e.symm ∘ Prod.map (Prod.fst ∘ e) (Prod.snd ∘ e) := by
    funext z i
    cases i <;> rfl
  rw [he]
  exact (MeasurePreserving.symm e h).comp (hl.prod hr)

def restore (r : RowWords) (x : Tape stock) : Tape stock
  | none => x none
  | some (.inl a) => x (some (.inl a))
  | some (.inr a) => (((r (.inr a)).val:ℤ):ℝ) / 2^(precision stock (some (.inr a)))

theorem restored (r : RowWords) (x : Tape stock) : raw (restore r x) = blend r (raw x) := by
  funext i
  cases i with
  | inl => rfl
  | inr a =>
    simp only [raw,restore,grid_word,blend]
    apply Fin.ext
    apply Int.ofNat_injective
    exact (Native.unsigned _ _).trans (Int.emod_eq_of_lt (by omega) (by exact_mod_cast (r (.inr a)).isLt))

def ksValue (s : Setup stock) (ct : Cipher) (x : Tape stock) :=
  running ((loaded s ct 0).switches (Native.fixedInput admissible) admissible (.normal stock)) (ksTerms stock) x

theorem ks_restore (s : Setup stock) (ct : Cipher) (r : RowWords) (x : Tape stock) :
    ksValue s ct (restore r x) = ksValue s ct x := by
  unfold ksValue running rowSum
  refine congrArg (quantize 32 (x none) + ·) ?_
  apply Finset.sum_congr rfl
  intro i hi
  let z := loaded s ct 0
  have he (j : Fin (halfStep stock.ksBits)) :
      restore r x (switchSlot (p := stock) i j) = x (switchSlot (p := stock) i j) := by
    rw [switchSlot,dite_eq_left (Finset.mem_range.mp hi)]
    rfl
  change _ * quantize _ (restore r x (switchSlot (p := stock) i (z.pick admissible i))) = _
  rw [he]
  rfl

def margin := Wide.budget stock - 24/4096
theorem margin_ok : fits 67 margin (addressProxy stock) = true := by decide +kernel

def exceeds (s : Setup stock) (ct : Cipher) (q : ℚ) (r : RowWords) :=
  ∀ x : Tape stock, x none = 0 → raw x = r → 1/8 - (q:ℝ) ≤ |ksValue s ct x|
theorem ks_fixed (s : Setup stock) (t : Twiddles) (ct : Cipher) (r : RowWords)
    {bits : ℕ} {q : ℚ} (ok : fits bits q (addressProxy stock) = true) :
    (rowDist rows).real {w | exceeds s ct q (blend r w)} ≤ 1/2^(bits+1) := by
  rw [← (raw_law rows).measureReal_eq (p := fun w => exceeds s ct q (blend r w))
    ((Set.to_countable _).measurableSet)]
  have h : HasLaw (fun x : Tape stock => x none) (Measure.dirac 0) (Native.keyLaw rows) :=
    drawLaw (ν := Measure.dirac 0) rows none
  have hz : ∀ᵐ x ∂Native.keyLaw rows, x none = 0 := by
    rw [← ae_map_iff h.aemeasurable (p := fun z => z = 0) (by simp),h.map_eq]
    simp
  let z := loaded s ct 0
  let m := (z.run (backend t z) 0 positive (Native.fixedInput admissible)
    admissible (bounded t z) rows).noise
  have ht : (Native.keyLaw rows).real {x | 1/8 - (q:ℝ) ≤ |ksValue s ct x|} ≤ 1/2^(bits+1) := by
    have hv : ((m.input + ksTerms stock * sqProxy stock.keySD : NNReal):ℝ) = (addressProxy stock:ℝ) := by
      rw [NNReal.coe_add, NNReal.coe_mul, m.input_eq]; simp [addressProxy]
    refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
      ((add_le_add (oneSide ok hv m.ks.finish) (oneSide ok hv m.ks.finish.neg)).trans ?_))
    · intro x hx
      change 1/8 - (q:ℝ) ≤ |ksValue s ct x| at hx
      exact le_abs.mp hx
    rw [pow_add,pow_add]; field_simp; norm_num
  refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)).trans ht
  filter_upwards [hz] with x hx
  intro he
  have hb := he (restore r x) hx (restored r x)
  rw [ks_restore] at hb
  exact hb
end Triple
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct
