import FormalProof4FHE.LWE.GSWOneCircularMixedUpper

/-! # A finite search space with one residue per unordered helper product -/

open scoped FormalProof4FHE
namespace FormalProof4FHE.LWE.GSWOneCircular.Mixed.Normal
open Fraction LatticeCrypto

abbrev Packed (q n r : ℕ) :=
  ({t : Index r // t.1 ≤ t.2} → ZMod (q^2)) × (Fin n → Fin r → ZMod q)

variable {q n r E T : ℕ} [NeZero q]

def pack (q : ℕ) (D : Data n r) : Packed q n r :=
  (fun t ↦ (coeff q (D.digits t.val) : ZMod (q^2)), fun i a ↦ (D.B i a : ZMod q))

def decode (x : ZMod (q^2)) : Digit :=
  let z := centeredRepr x
  let lo := centeredRepr (z : ZMod q)
  ⟨(z - lo) / (q:ℤ), lo⟩

def unpack (p : Packed q n r) : Data n r :=
  ⟨fun t ↦ if h : t.1 ≤ t.2 then decode (p.1 ⟨t,h⟩) else ⟨0,0⟩,
    fun i a ↦ centeredRepr (p.2 i a)⟩

theorem small_cast {a : ℤ} (h : 2 * a.natAbs < q) : centeredRepr (a : ZMod q) = a :=
  centeredRepr_intCast_eq a (by omega) (by omega)

theorem decode_coeff (d : Digit) (h : 2 * (d.high.natAbs + d.low.natAbs) < q) :
    decode (q := q) (coeff q d : ZMod (q^2)) = d := by
  have hq := NeZero.pos q
  have hb : 2 * (coeff q d).natAbs < q^2 := by
    have ha : (coeff q d).natAbs ≤ q * (d.high.natAbs + d.low.natAbs) := by
      refine (Int.natAbs_add_le _ _).trans ?_
      rw [Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_add]
      exact Nat.add_le_add_left (Nat.le_mul_of_pos_left _ hq) _
    rw [sq]
    exact (Nat.mul_le_mul_left 2 ha).trans_lt (by
      rw [Nat.mul_left_comm]; exact Nat.mul_lt_mul_of_pos_left h hq)
  have hl : centeredRepr (coeff q d : ZMod q) = d.low := by
    simp only [coeff, Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self,
      zero_mul, zero_add]
    exact small_cast (by omega)
  unfold decode
  rw [small_cast hb]
  dsimp only
  rw [hl, coeff, add_sub_cancel_right, Int.mul_ediv_cancel_left _ (by omega : (q:ℤ) ≠ 0)]

variable (X : BatchTranscript (ZMod q) n r) (D : Data n r) (u v : Fin n) (W : ℕ)

theorem unpack_pack_of_cost (ht : Triangular D) (he : 0 < E) (hq : 2*T < q)
    (hm : (∑ t, charge n E (D.digits t)) + (∑ i, ∑ a, (D.B i a).natAbs * E) ≤ T) :
    unpack (pack q D) = D := by
  suffices hd : (unpack (pack q D)).digits = D.digits ∧ (unpack (pack q D)).B = D.B by
    exact congrArg₂ Data.mk hd.1 hd.2
  constructor
  · funext t
    simp only [unpack, pack]
    split
    next =>
      apply decode_coeff
      have hc : charge n E (D.digits t) ≤ T :=
        (Finset.single_le_sum (f := fun t ↦ charge n E (D.digits t))
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ t)).trans (by omega)
      unfold charge at hc
      have hh := Nat.le_mul_of_pos_right (D.digits t).high.natAbs (show 0 < E*E by positivity)
      have hl := Nat.le_mul_of_pos_right (D.digits t).low.natAbs
        (show 0 < E*E + 2*(n+1+E)*E by positivity)
      omega
    next hlt => exact (ht t.1 t.2 (lt_of_not_ge hlt)).symm
  · funext i a
    apply small_cast
    have hb : (D.B i a).natAbs * E ≤ T := by
      refine (Finset.single_le_sum (f := fun j ↦ (D.B i j).natAbs * E)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ a)).trans ?_
      refine (Finset.single_le_sum (f := fun k ↦ ∑ j, (D.B k j).natAbs * E)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans ?_
      omega
    change 2 * (D.B i a).natAbs < q
    have := Nat.le_mul_of_pos_right (D.B i a).natAbs he
    omega

theorem unpack_pack (ht : Triangular D) (he : 0 < E) (hq : 2*T < q)
    (h : score X D u v W E ≤ q*T) : unpack (pack q D) = D := by
  unfold score at h
  have hm : (∑ t, charge n E (D.digits t)) + (∑ i, ∑ a, (D.B i a).natAbs * E) ≤ T :=
    Nat.le_of_mul_le_mul_left (by omega) (NeZero.pos q)
  exact unpack_pack_of_cost D ht he hq hm

theorem finite_iff (he : 0 < E) (hq : 2*T < q) :
    (∃ C, Valid X C u v W E T) ↔
    ∃ p : Packed q n r, score X (unpack p) u v W E ≤ q*T := by
  constructor
  · rintro ⟨C,h⟩
    have hd := (optimal X (forget C) u v W E T).mpr ⟨C,rfl,h⟩
    have hu := (score_upper X (forget C) u v W E).trans hd
    refine ⟨pack q (upper (forget C)), ?_⟩
    rw [unpack_pack X _ u v W (triangular_upper _) he hq hu]
    exact hu
  · rintro ⟨p,h⟩
    exact ⟨_, (finish_iff X _ u v W E T).mpr h⟩

end FormalProof4FHE.LWE.GSWOneCircular.Mixed.Normal
