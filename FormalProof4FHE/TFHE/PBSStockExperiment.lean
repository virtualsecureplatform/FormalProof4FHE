module

public import FormalProof4FHE.TFHE.PBSPrimitive

@[expose] public section

/-! A completely specified stock one-call experiment.

This specialization draws the binary secret shared by both levels,
the 394 ternary suffix coefficients, the suffix of the input mask
and the 16-bit masks of the switching table. The more general theorem
allows every one of these choices to be fixed. -/

namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive

open MeasureTheory Words Words.Fourier Words.Fourier.Stockham Projected
open scoped BigOperators

noncomputable section

abbrev Suffix := Fin (switched stock)
abbrev SwitchMasks := Suffix → Fin stock.ksRows → Fin (halfStep stock.ksBits) →
  RoundIdx → TorusWord stock.lowBits

/-- The product is finite. Its uniform law makes all these primitive
coordinates independent. The two levels use the same binary key. -/
abbrev Base := (RoundIdx → Bool) × (Suffix → Fin 3) × (Suffix → Word) × SwitchMasks

def baseSetup (b : Base) : Setup stock where
  key := b.1
  suffixKey i := ((b.2.1 i).val:ℤ) - 1
  small i := by rw [abs_le]; have := (b.2.1 i).isLt; omega
  suffixMask i := (b.2.2.1 i).val
  switchMask i r j k :=
    if h : j < halfStep stock.ksBits then (b.2.2.2 i r ⟨j,h⟩ k).val else 0
  -- Both fields are replaced by the fresh word coordinates in instantiate.
  prefixMask := 0
  ringMask := 0

abbrev StockDraw := Base × Draw

instance base_nonempty : Nonempty Base :=
  ⟨fun _ => false, fun _ => 0, fun _ => 0, fun _ _ _ _ => ⟨0, by decide +kernel⟩⟩

def stockExperiment (rows : RowLaws stock) : Measure StockDraw :=
  (uniform Base).prod (experiment (fresh rows) rows)

instance stockExperiment_prob (rows : RowLaws stock) : IsProbabilityMeasure (stockExperiment rows) := by
  unfold stockExperiment
  infer_instance

def sampledSetup (d : StockDraw) := instantiate (baseSetup d.1) d.2.1

variable (t : Twiddles) {lut : LUT} {center : ℤ} {bit : Bool}

/-- All secret, input and evaluation key words are now drawn inside
the probability space. Any certified primitive error laws may be used. -/
theorem stock40 (rows : RowLaws stock) (hw : checkWindow lut center bit = true) :
    (stockExperiment rows).real {d | Native.execute (t.library stock) (sampledSetup d)
      center (values d.2.2) lut ≠ bit} ≤ 1 / 2^40 :=
  mixture40 t (fresh rows) rows (uniform Base) baseSetup hw

/-- A Boolean refresh with the standard ideal primitive sampler. -/
theorem boolean40 (b : Bool) :
    (stockExperiment (.normal stock)).real {d | Native.execute (t.library stock) (sampledSetup d)
      (encodeWord b) (values d.2.2) positive ≠ b} ≤ 1 / 2^40 :=
  stock40 t (.normal stock) ((checkWindow_iff _ _ _).mpr (refreshWindow b))

end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive
