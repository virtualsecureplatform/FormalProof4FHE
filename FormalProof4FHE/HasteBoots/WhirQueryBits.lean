module
public import FormalProof4FHE.HasteBoots.WhirPartialQueries

@[expose] public section
/-! A partial word loses at most the number of previously exposed
bits retained by the WHIR index mask. -/
namespace FormalProof4FHE.HasteBoots.WhirQueryBits
open InputIndexedOracle NativeTranscript MeasureTheory
open WhirLogSelection (Trace seen)
open WhirPartialQueries (Word coord chance fill weight fraction)
open CanonicalByteMask (decode low)
open OracleSpec OracleComp
open scoped Classical
noncomputable section

variable {t : ℕ} (bits : ℕ) (l : Trace) (x : Input) (i : Fin t)

def width (j : Fin 8) :=
  if coord x i j ∈ seen l then min 8 (bits - 8*j.val) else 0

def cost := ∑ j, width bits l x i j

abbrev Residue := (j : Fin 8) → Fin (2 ^ width bits l x i j)

def residue (a : Word) : Residue bits l x i :=
  fun j => ⟨(a j).val % 2 ^ width bits l x i j,Nat.mod_lt _ (by positivity)⟩

set_option maxHeartbeats 600000 in
theorem recover (a b : Word) (same : residue bits l x i a = residue bits l x i b)
    (eq : low bits (fill l x i a) = low bits (fill l x i b)) : low bits a = low bits b := by
  have masked : decode (fill l x i b) ≡ decode (fill l x i a) [MOD 2^bits] :=
    congrArg Fin.val eq.symm
  apply Fin.ext
  change decode a ≡ decode b [MOD 2^bits]
  apply Nat.ModEq.add_right_cancel masked
  simp only [CanonicalByteMask.decode_eq_sum,← Finset.sum_add_distrib]
  unfold Nat.ModEq
  rw [Finset.sum_nat_mod]
  conv_rhs => rw [Finset.sum_nat_mod]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  by_cases m : coord x i j ∈ seen l
  · have val : (a j).val ≡ (b j).val [MOD 2^width bits l x i j] :=
      congrArg Fin.val (congrFun same j)
    rw [width,ite_eq_left m] at val
    simp only [fill,ite_eq_left m]
    by_cases full : 8 ≤ bits - 8*j.val
    · rw [min_eq_left full] at val
      have e : (a j).val = (b j).val := by
        change (a j).val % 256 = (b j).val % 256 at val
        rwa [Nat.mod_eq_of_lt (a j).isLt,Nat.mod_eq_of_lt (b j).isLt] at val
      rw [e]
    · rw [min_eq_right (by omega)] at val
      have dvd : 2^bits ∣ (2^(bits - 8*j.val) * 256^j.val : ℕ) := by
        rw [show (256 : ℕ) = 2^8 by decide,← pow_mul,← pow_add]
        exact pow_dvd_pow _ (by omega)
      exact (Nat.ModEq.of_dvd dvd (val.mul_right' _)).add (Nat.ModEq.refl _)
  · simp only [fill,ite_eq_right m]
    rw [add_comm]

variable (good : Finset (Fin (2^bits)))

theorem count (fits : bits ≤ 64) :
    (Finset.univ.filter fun a : Word => low bits (fill l x i a) ∈ good).card ≤
      2^(64-bits) * good.card * 2^cost bits l x i := by
  rw [← Fintype.card_subtype]
  let pack : {a : Word // low bits (fill l x i a) ∈ good} → (Fin (2^(64-bits)) × ↥good) × Residue bits l x i := fun a =>
    (((CanonicalByteMask.split bits 8 fits a.val).1,
      ⟨low bits (fill l x i a.val),a.property⟩),residue bits l x i a.val)
  have inj : Function.Injective pack := by
    intro a b eq
    apply Subtype.ext
    apply (CanonicalByteMask.split bits 8 fits).injective
    apply Prod.ext
    · exact congrArg (fun z => z.1.1) eq
    rw [CanonicalByteMask.split_snd,CanonicalByteMask.split_snd]
    exact recover bits l x i a.val b.val (congrArg Prod.snd eq) (congrArg (fun z => z.1.2.val) eq)
  have h := Fintype.card_le_of_injective pack inj
  simp only [Fintype.card_coe,Fintype.card_prod,Fintype.card_fin,Residue,Fintype.card_pi,
    Finset.prod_pow_eq_pow_sum] at h
  exact h

theorem ratio (fits : bits ≤ 64) (d k : ℕ) :
    ((2^(64-bits) * d * 2^k : ℕ) : ENNReal) / (256^8 : ℕ) =
      2^k * ((d : ENNReal) / 2^bits) := by
  rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_div,ENNReal.toReal_natCast,ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_ofNat,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  have size : (256 : ℝ)^8 = 2^(64-bits)*2^bits := by
    rw [← pow_add,Nat.sub_add_cancel fits]
    norm_num
  rw [size]
  field_simp

theorem chance_bound (fits : bits ≤ 64) :
    chance bits good l x i ≤ 2^cost bits l x i * fraction bits good := by
  rw [chance,SampleableType.prEvent_uniformSample]
  refine (ENNReal.div_le_div_right (Nat.cast_le.mpr (count bits l x i good fits)) _).trans ?_
  rw [show Fintype.card Word = 256^8 by simp only [Word,Byte,Fintype.card_fun,Fintype.card_fin]]
  exact (ratio bits fits _ _).le

def total (n : ℕ) := ∑ j : Fin n, cost bits l x j

theorem capped (fits : bits ≤ 64) (n : ℕ) :
    weight bits good l x n ≤
      ∏ j : Fin n, min 1 (2^cost bits l x j * fraction bits good) :=
  Finset.prod_le_prod fun j _ =>
    le_min (prEvent_le_one _) (chance_bound bits l x j good fits)

theorem bound (fits : bits ≤ 64) (n : ℕ) :
    weight bits good l x n ≤ 2^total bits l x n * fraction bits good ^ n := by
  refine (capped bits l x good fits n).trans ?_
  refine (Finset.prod_le_prod (fun j _ => min_le_right (1 : ENNReal)
    (2^cost bits l x j * fraction bits good))).trans ?_
  rw [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin]
  exact le_rfl

end
end FormalProof4FHE.HasteBoots.WhirQueryBits
