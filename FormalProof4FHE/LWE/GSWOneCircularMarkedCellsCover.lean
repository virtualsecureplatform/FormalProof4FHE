import FormalProof4FHE.LWE.GSWOneCircularTableShiftSymbols

/-! # Encoding changes through selected endpoints -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.MarkedCells

open GSWSelfKey Prediction GSWSampling Security GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageParameters RecursiveQuadraticParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot smaller)
open Extrapolate (score)
open BoundedMoment
open StoredParity.Circuit (Circular)
open TFHE.NoiseBounds GSWQuadraticPreimageGSW
open NativeBias (uniform_average iid_average)
open HelperEntropy (padding modulus_split high)
open Recycle (encode rows)
open NativeTriangle (realCost correction reader raiseBatch compiled_bound)
open PrecisionGates (twoWidths twoWidths_fits)

open NativeTriangle (down low low_apply move)
open NativeShift (shifted shifted_gates)
open BareTriangle (sample output project projected observer)

open BlockChoice (countAt cells hint)
open ChoiceTable (blocks key)
open NativeTriangle (DimFamily)
open FreshSphere (order)
open SparseClique (few)
open TableShift (deviation amplify)

/-! ## Encoding a small set of selected cells -/

section

def capacity (k : ℕ) := (k+1)/32
def extra (k : ℕ) := (order k/16)*(k+1)

abbrev Menu (k d : ℕ) := ↥(few d (capacity k))

theorem card {k d : ℕ} (hg : 128 ≤ order k) (hd : d ≤ dimension k)
    (hh : capacity k ≤ d) :
    Fintype.card (Menu k d) * 2^extra k ≤ 2^hint k := by
  let g := order k
  let t := 5*g+7
  have h : d ≤ 2^t := by
    refine hd.trans ((Nat.le_succ _).trans ?_)
    exact (Nat.le_pow_clog (by decide : 1 < 2) (dimension k+1)).trans
      (Nat.pow_le_pow_right (by decide) (FreshSphere.cost k))
  have hc := SparseClique.few_le (n := d) _ hh
  have h1 : (few d (capacity k)).card ≤ 2^((t+1)*capacity k) := by
    rw [add_mul,one_mul,pow_add,pow_mul]
    exact hc.trans (Nat.mul_le_mul_right _ ((Nat.choose_le_pow d _).trans
      (Nat.pow_le_pow_left h _)))
  rw [Fintype.card_coe]
  refine (Nat.mul_le_mul_right _ h1).trans ?_
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have ha : t+1 + 32*(g/16) ≤ 32*(g/4) := by unfold t g; omega
  have hb := Nat.mul_le_mul_right (k+1) ha
  have hh := Nat.mul_le_mul_left (t+1) (show 32*capacity k ≤ k+1 by unfold capacity; omega)
  change (t+1)*capacity k + g/16*(k+1) ≤ g/4*(k+1)
  nlinarith only [hh,hb]

theorem capacity_le (m : DimFamily) {k : ℕ} (hk : atRoot k ≤ k) :
    capacity k ≤ m.len k := by
  refine le_trans ?_ (m.lower k hk)
  rw [NativeTriangle.dim_eq k hk]
  unfold capacity scale
  omega

def tag {k d : ℕ} (V : Finset (Fin d)) (h : V.card ≤ capacity k) : Menu k d :=
  ⟨V,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩

end

/-! ## Restoring the marked changes incident to chosen cells -/

section

variable {d q : ℕ}

abbrev Pairs (d : ℕ) := Finset (Triangle.Index d)

def picked (s : Bits d) (V : Finset (Fin d)) := ∀ i ∈ V, s i = true

def hit (V : Finset (Fin d)) (c : Triangle.Index d) :=
  (Half.pair c).1 ∈ V ∨ (Half.pair c).2 ∈ V

noncomputable def incident (V : Finset (Fin d)) (R : Pairs d) : Pairs d :=
  R.filter (hit V)

def signal (a : ℕ) (s : Bits d) (R : Pairs d) (c : Triangle.Index d) : ZMod q :=
  if c ∈ R then Triangle.signal a s c else 0

def right (V : Finset (Fin d)) (c : Triangle.Index d) :=
  if (Half.pair c).1 ∈ V then (Half.pair c).2 else (Half.pair c).1

def matrix (V : Finset (Fin d)) (R : Pairs d) :
    Matrix (Fin d) (Triangle.Index d) (ZMod q) :=
  fun i c ↦ if c ∈ R then (Pi.single (right V c) (1:ZMod q) : Fin d → ZMod q) i else 0

def rule (V : Finset (Fin d)) (R : Pairs d) :
    BatchTranscript (ZMod q) d (d.choose 2) := (matrix V R,0)

theorem at_cell (a : ℕ) (s : Bits d) (V : Finset (Fin d)) (R : Pairs d) (c : Triangle.Index d) :
    TableShift.phase s ((2:ZMod q)^a • rule (q := q) V R) c =
      if c ∈ R then -((2:ZMod q)^a * binaryEmbed s (right V c)) else 0 := by
  change (2:ZMod q)^a * 0 - (binaryEmbed s ⬝ᵥ
    fun i ↦ (2:ZMod q)^a * matrix V R i c) = _
  by_cases h : c ∈ R
  · simp only [matrix,ite_eq_left h,mul_zero,zero_sub]
    have he : (fun i ↦ (2:ZMod q)^a *
        (Pi.single (right V c) (1:ZMod q) : Fin d → ZMod q) i) =
        Pi.single (right V c) ((2:ZMod q)^a) := by
      funext i
      by_cases hi : i = right V c <;> simp [hi]
    rw [he,dotProduct_single,mul_comm]
  simp [matrix,h,dotProduct]

theorem restore (a : ℕ) (s : Bits d) (V : Finset (Fin d)) (R : Pairs d) (hv : picked s V) :
    TableShift.phase s ((2:ZMod q)^a • rule (q := q) V (incident V R)) =
      signal a s (incident V R) := by
  funext c
  rw [at_cell,signal]
  by_cases h : c ∈ incident V R
  · rw [ite_eq_left h,ite_eq_left h]
    have hh := (Finset.mem_filter.mp h).2
    obtain ⟨i,j,hij,rfl⟩ := Triangle.covers c
    simp only [hit,Half.pair_rank] at hh
    simp only [right,Half.pair_rank,Triangle.signal_rank]
    by_cases hi : i ∈ V
    · simp [hi,binaryEmbed,hv i hi]
    · simp [hi,binaryEmbed,hv j (hh.resolve_left hi)]
  rw [ite_eq_right h,ite_eq_right h]

def covers (s : Bits d) (V : Finset (Fin d)) (R : Pairs d) :=
  ∀ c ∈ R, s (Half.pair c).1 = true → s (Half.pair c).2 = true → hit V c

theorem covered (a : ℕ) (s : Bits d) (V : Finset (Fin d)) (R : Pairs d) (hv : covers s V R) :
    signal (q := q) a s (incident V R) = signal a s R := by
  funext c
  by_cases h : c ∈ R
  · by_cases hc : hit V c
    · simp [signal,incident,h,hc]
    have ht := hv c h
    simp only [signal,incident,Finset.mem_filter,hc,and_false,ite_false,ite_eq_left h]
    obtain ⟨i,j,hij,rfl⟩ := Triangle.covers c
    simp only [Half.pair_rank] at ht
    rw [Triangle.signal_rank]
    by_cases hi : s i = true
    · have hj : s j ≠ true := fun hj ↦ hc (ht hi hj)
      simp [binaryEmbed,hj]
    simp [binaryEmbed,hi]
  simp [signal,incident,h]

end

end FormalProof4FHE.LWE.GSWOneCircular.MarkedCells
