module
public import FormalProof4FHE.HasteBoots.HayateShared
public import FormalProof4FHE.HasteBoots.PackedZeroOracle

@[expose] public section
/-!
# Packed base-field vectors in one transcript request

An equality request flattens the eight points lane by lane. The first
reduction requests a row-major mixing matrix followed by the eight row
challenges. Each ordinary sumcheck request returns one vector of eight.
The same byte-tape loss bound covers all three message shapes.
-/
namespace FormalProof4FHE.HasteBoots.HayateAtomic

open NativeFields (Goldilocks goldilocks_card goldilocksModulus)
open HayateCubic (Pool)
open HayateCoins (Vector drawVec vector)
open HayateCandidates.Book (unionRisk)
open HayateTape (fraction)
open HayateScript HayateChecks
open OracleSpec OracleComp
open scoped Classical ENNReal
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 1024

abbrev F := Goldilocks
abbrev V := Vector 8
abbrev Points (n : ℕ) := PackedZeroReduction.Points F n 8
abbrev Coins := PackedZeroReduction.Coins F 8

def matrix (n : ℕ) : Vector (8*n) ≃ Points n :=
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl F)).trans (Equiv.curry _ _ _)

def first : Vector 72 ≃ Coins :=
  ((Equiv.arrowCongr (finSumFinEquiv (m := 64) (n := 8)).symm (Equiv.refl F)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)).trans
    (Equiv.prodCongr (matrix 8) (Equiv.refl V))

theorem index (n : ℕ) (v : Vector (8*n)) (i : Fin 8) (l : Fin n) :
    matrix n v i l = v ⟨l.val+n*i.val,by have := i.isLt; nlinarith [l.isLt]⟩ := rfl

theorem first_order (v : Vector 72) (i l : Fin 8) :
    (first v).1 i l = v ⟨l.val+8*i.val,by omega⟩ ∧
      (first v).2 i = v ⟨64+i.val,by omega⟩ := ⟨rfl,rfl⟩

variable {I Y : Type} {log : Log} {n : ℕ} [Fintype Y]

theorem reindex (e : Vector n ≃ Y) (b : Y → Prop) :
    fraction (fun v => b (e v)) = fraction b := by
  have card := Fintype.card_congr (e.subtypeEquiv (p := fun v => b (e v))
    (q := b) (fun _ => Iff.rfl))
  rw [Fintype.card_subtype,Fintype.card_subtype] at card
  simp only [fraction,HayateFiatShamir.rate,card,Fintype.card_congr e]

def rare (b : Y → Prop) := fraction b ≤ 1/(2:ℝ)^400

theorem impossible (b : Y → Prop) (never : ∀ y, ¬ b y) : rare b := by
  unfold rare fraction HayateFiatShamir.rate
  simp [never]

theorem from_uniform [SampleableType Y] {d : ℕ} (cap : d ≤ 128) (b : Y → Prop)
    (h : Pr{let v ← $ᵗ Y}[b v] ≤ ((d : ℝ≥0∞) / Fintype.card F)^8) :
    rare b := by
  have ne : ((d : ℝ≥0∞) / Fintype.card F)^8 ≠ ∞ := by
    apply ENNReal.pow_ne_top
    exact ENNReal.div_ne_top (by simp) (by positivity)
  have small := ENNReal.toReal_mono ne h
  rw [HayateTape.real_uniform,ENNReal.toReal_pow,ENNReal.toReal_div,ENNReal.toReal_natCast,
    ENNReal.toReal_natCast,goldilocks_card] at small
  unfold rare
  have bound : (d : ℝ) ≤ 128 := by exact_mod_cast cap
  refine small.trans (le_trans (pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_right bound (by positivity)) _) ?_)
  norm_num [goldilocksModulus]

variable (p : Pool I) (e : Vector n ≃ Y) (b : I → Y → Prop)
    (size : n ≤ 548) (bound : ∀ i ∈ p.list, rare (b i))

def event (x : Vector n) := unionRisk p.list b (e x)

include bound size in
theorem price : HayateCosts.light (drawVec (event p e b)) := by
  have h : fraction (event p e b) ≤ (2:ℝ)^35 * (1/(2:ℝ)^400) := by
    unfold event
    rw [reindex]
    exact (HayateShared.union_fraction _ b _ bound).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast p.bound) (by positivity))
  exact (HayateCoins.cost size _).trans ((add_le_add le_rfl h).trans (by norm_num))

def test (limit : n ≤ 548) (cost : ∀ i ∈ p.list, rare (b i)) : Test :=
  ⟨drawVec (event p e b),(price p e b limit cost).trans (by norm_num)⟩

def play (limit : n ≤ 548) (cost : ∀ i ∈ p.list, rare (b i)) : Script Y [false] :=
  (Script.narrow (test p e b limit cost) (price p e b limit cost)).map fun raw => e (vector n raw)

theorem clean {y : Y} (safe : Safe log) (run : Runs log (play p e b size bound) y)
    {i : I} (hi : i ∈ p.list) : ¬ b i y := by
  obtain ⟨raw,hr,rfl⟩ := run.map
  exact fun err => HayateCoins.avoid safe (bad := event p e b) hr.narrow ⟨i,hi,err⟩

end
end FormalProof4FHE.HasteBoots.HayateAtomic
