import FormalProof4FHE.LWE.GSWOneCircularDigitFamily

/-! # Querying a secret parity through a public change of one triangular mask -/

open Matrix OracleComp
open scoped FormalProof4FHE

namespace FormalProof4FHE.LWE.GSWOneCircular.Query
open GSWSelfKey Recycle High Prediction

variable {q d : ℕ} [NeZero q] (s u : Bits d)

def overlap : ℕ := ∑ i, if s i && u i then 1 else 0

def label : Bool := decide (overlap s u % 2 = 1)

omit [NeZero q] in
theorem inner :
    dotProduct (binaryEmbed s) (binaryEmbed u) = (overlap s u : ZMod q) := by
  simp only [overlap, dotProduct, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases hs : s i <;> cases hu : u i <;> simp [binaryEmbed, hs, hu]

omit [NeZero q] in
theorem even_part (b : Bool) :
    ∃ v : ZMod q, (overlap s u : ZMod q) + bit b = 2*v + bit (xor (label s u) b) := by
  have hc : (overlap s u : ZMod q) = (2 : ZMod q)*(↑(overlap s u / 2) : ZMod q) + bit (label s u) := by
    have hm : ((overlap s u % 2 : ℕ) : ZMod q) = bit (label s u) := by
      rcases Nat.mod_two_eq_zero_or_one (overlap s u) with h|h <;> simp [label, bit, h]
    rw [← hm, ← Nat.cast_ofNat (R := ZMod q) (n := 2), ← Nat.cast_mul, ← Nat.cast_add,
      Nat.div_add_mod]
  rw [hc]
  refine ⟨(↑(overlap s u / 2) : ZMod q) + bit (label s u && b), ?_⟩
  cases label s u <;> cases b <;> simp [bit]
  all_goals ring

variable (a h j k : ℕ)
local notation "N" => d.choose 2
local notation "Raw" => BatchTranscript (ZMod q) d (d.choose 2)

def delta : Table (Vec q d) N :=
  fun c ↦ if c.val = j ∧ j < h.choose 2 then (2 : ZMod q)^(a+k) • binaryEmbed u else 0

def changeMask (X : Raw) := (X.1 - rows (delta u a h j k), X.2)

omit [NeZero q] in
theorem phase (b : Bool) (v : ZMod q)
    (hv : (overlap s u : ZMod q) + bit b = 2*v + bit (xor (label s u) b))
    (z : Vec q N) (w : ZMod q) :
    vecMul (binaryEmbed s) (rows (delta u a h j k)) + noise a h j k z (2*w + bit b) =
      noise a h j k z (2*(w+v) + bit (xor (label s u) b)) := by
  funext c
  change dotProduct (binaryEmbed s) (delta (q := q) u a h j k c) + _ = _
  unfold delta noise
  split
  · rw [dotProduct_smul, smul_eq_mul, inner]
    linear_combination (2 : ZMod q)^(a+k) * hv
  · simp

variable (K : BatchTranscript (ZMod q) d (d.choose 2) → ProbComp Bool)

def probe (X : Raw) (b : Bool) : ProbComp Bool := do
  let z ← $ᵗ Vec q N
  let w ← $ᵗ ZMod q
  K (X.1, X.2 + noise a h j k z (2*w + bit b))

def fixed (f : Vec q N) (A : Table (Vec q d) N) :=
  encode (binaryEmbed s) A (f + Triangle.signal (q := q) a s)

theorem probe_law (f : Vec q N) (b : Bool) :
    evalDist (do
      let A ← $ᵗ Table (Vec q d) N
      probe a h j k K (changeMask u a h j k (fixed s a f A)) b) =
    evalDist (do
      let A ← $ᵗ Table (Vec q d) N
      probe a h j k K (fixed s a f A) (xor (label s u) b)) := by
  obtain ⟨v,hv⟩ := even_part (q := q) s u b
  let M := delta (q := q) u a h j k
  let E := Equiv.addRight M
  conv_lhs => rw [← evalDist_bind_bijective_uniform_cross E E.bijective]
  refine evalDist_bind_congr' _ fun A ↦ ?_
  unfold probe
  refine evalDist_bind_congr' _ fun z ↦ ?_
  let V := Equiv.addRight v
  conv_rhs => rw [← evalDist_bind_bijective_uniform_cross V V.bijective]
  refine evalDist_bind_congr' _ fun w ↦ ?_
  have hm : rows (E A) = rows A + rows M := rfl
  rw [show V w = w+v from rfl, ← phase s u a h j k b v hv]
  simp only [changeMask, fixed, encode, batch, hm, M, add_sub_cancel_right, vecMul_add]
  congr 2
  abel

end FormalProof4FHE.LWE.GSWOneCircular.Query
