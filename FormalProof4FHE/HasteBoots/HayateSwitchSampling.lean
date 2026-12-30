module
public import FormalProof4FHE.HasteBoots.HayateSwitchClean

@[expose] public section
/-! Bound the number of bad sample tapes by induction on the actual number of folds. Every node uses the same tape. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch
open Finset Module HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

variable {E I J : Type} [Field E] [Fintype I] [Fintype J] [Fintype E] {m t d : ℕ}
variable (C : I → (J → E) →ₗ[E] E) (A : ℕ) (e : J → Bits m) (z : Tape m t E)

def tapes (e : J → Bits m) (t : ℕ) (y : Table I d E) :=
  univ.filter fun z : Tape m t E => ¬ Clean C A e z y

def weight (q L H d : ℕ) :=
  (L.choose 2 * ∑ j ∈ range (d+1), q^j) * H +
    (q*L).choose 3 * ∑ j ∈ range d, q^j

theorem weight_zero (q L H : ℕ) : weight q L H 0 = L.choose 2 * H := by
  simp [weight]

theorem geometric_succ (q d : ℕ) :
    (∑ j ∈ range (d+1), q^j) = 1 + q * ∑ j ∈ range d, q^j := by
  rw [sum_range_succ',mul_sum]
  simp only [pow_succ',pow_zero,add_comm]

theorem weight_succ (q L H d : ℕ) :
    weight q L H (d+1) = L.choose 2 * H + (q*L).choose 3 + q * weight q L H d := by
  unfold weight
  rw [geometric_succ q (d+1),geometric_succ q d]
  ring

def per (m t q : ℕ) := (m * q^m / q)^t

def Short (L : ℕ) :=
  ∀ d : ℕ, lists univ (fun i => bundle (R := Bits d) C i) A L

variable {C A e} {L : ℕ}
local notation "q" => Fintype.card E
local notation "H" => Nat.choose (M I A) 2

theorem count_tapes (inj : Function.Injective e) (list : Short C A L) (t : ℕ)
    (y : Table I d E) :
    (tapes C A e t y).card * H ≤ weight q L H d * per m t q := by
  let clashes := fun {d} (y : Table I d E) =>
    univ.filter fun z : Tape m t E => collision C A e z y
  have two {d} (y : Table I d E) : (clashes y).card ≤ L.choose 2 * per m t q :=
    (pairs _ _ _ (separates_read (t := t) e inj) (parents C A y)).trans
      (Nat.mul_le_mul_right _ (Nat.choose_le_choose _ (near_size (C := bundle C) (list d) y)))
  induction d with
  | zero =>
    have sub : tapes C A e t y ⊆ clashes y := by
      intro z hz
      exact mem_filter.mpr ⟨mem_univ _,not_not.mp (mem_filter.mp hz).2⟩
    rw [weight_zero,mul_right_comm]
    exact Nat.mul_le_mul_right _ ((card_le_card sub).trans (two y))
  | succ d ih =>
    let heavy := univ.filter fun z : Tape m t E =>
      H ≤ (remaining (children C A y) (read e z)).card
    have three : heavy.card * H ≤ (q*L).choose 3 * per m t q := by
      have sz := book_size (C := bundle C) (list d) (takeBit false y) (slope y)
      rw [mul_comm] at sz
      exact (triples _ _ _ (separates_read (t := t) e inj) (children C A y) H).trans
        (Nat.mul_le_mul_right _ (Nat.choose_le_choose _ sz))
    let later := univ.biUnion fun x => tapes C A e t (fold y x)
    have below : later.card * H ≤ q * (weight q L H d * per m t q) := by
      refine (Nat.mul_le_mul_right _ card_biUnion_le).trans ?_
      rw [sum_mul,← card_univ,← smul_eq_mul,← sum_const]
      exact sum_le_sum fun x _ => ih (fold y x)
    have sub : tapes C A e t y ⊆ clashes y ∪ heavy ∪ later := by
      intro z hz
      by_contra h
      obtain ⟨h1,h2⟩ := not_or.mp (mt mem_union.mpr h)
      obtain ⟨h3,h4⟩ := not_or.mp (mt mem_union.mpr h1)
      apply (mem_filter.mp hz).2
      refine ⟨fun h => h3 (mem_filter.mpr ⟨mem_univ _,h⟩),
        fun h => h4 (mem_filter.mpr ⟨mem_univ _,h⟩),fun x => ?_⟩
      exact Classical.byContradiction fun bad =>
        h2 (mem_biUnion.mpr ⟨x,mem_univ _,mem_filter.mpr ⟨mem_univ _,bad⟩⟩)
    have sum := (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
    refine (Nat.mul_le_mul_right _ sum).trans ?_
    rw [add_mul,add_mul,weight_succ]
    refine (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ (two y)) three) below).trans ?_
    exact le_of_eq (by ring)

theorem weight_mono {d b : ℕ} (le : d ≤ b) (u l h : ℕ) :
    weight u l h d ≤ weight u l h b := by
  unfold weight
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
    (sum_le_sum_of_subset (range_mono (by omega))))) (Nat.mul_le_mul_left _
    (sum_le_sum_of_subset (range_mono le)))

private theorem scale_per (m t u W H' B : ℕ) (pos : 0 < u)
    (rate : W * m^t * B ≤ H' * u^t) :
    W * per m t u * B ≤ (u^m)^t * H' := by
  apply Nat.le_of_mul_le_mul_right _ (pow_pos pos t)
  have loss : per m t u * u^t ≤ m^t * (u^m)^t := by
    rw [per,← mul_pow,← mul_pow]
    exact Nat.pow_le_pow_left (Nat.div_mul_le_self _ _) _
  calc
    _ = W * (per m t u * u^t) * B := by ac_rfl
    _ ≤ W * (m^t * (u^m)^t) * B := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ loss)
    _ = W * m^t * B * (u^m)^t := by ac_rfl
    _ ≤ H' * u^t * (u^m)^t := Nat.mul_le_mul_right _ rate
    _ = _ := by rw [mul_right_comm, mul_comm H']

theorem sample_bound (inj : Function.Injective e) (list : Short C A L) {b B : ℕ}
    (depth : d ≤ b) (room : A < Fintype.card I)
    (rate : weight q L H b * m^t * B ≤ H * q^t) (y : Table I d E) :
    (tapes C A e t y).card * B ≤ Fintype.card (Tape m t E) := by
  have pos : 0 < H := Nat.choose_pos (by unfold M; omega)
  apply Nat.le_of_mul_le_mul_right _ pos
  rw [mul_right_comm,show Fintype.card (Tape m t E) = (q^m)^t by simp [Tape]]
  exact (Nat.mul_le_mul_right _ ((count_tapes inj list t y).trans
    (Nat.mul_le_mul_right _ (weight_mono depth _ _ _)))).trans
    (scale_per m t q _ _ B Fintype.card_pos rate)


end
end FormalProof4FHE.HasteBoots.HayateSwitch
