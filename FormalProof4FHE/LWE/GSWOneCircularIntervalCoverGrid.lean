import FormalProof4FHE.LWE.GSWOneCircularIntervalCoverTrit
import FormalProof4FHE.LWE.GSWOneCircularHintLineMultiplier

/-! # Extracting four fixed successful public targets from a dense set -/

open scoped Classical BigOperators FormalProof4FHE

namespace FormalProof4FHE.LWE.GSWOneCircular.IntervalCover.Circuit.Gates.Accept.Grid

variable {X Y : Type} [Fintype X] [Fintype Y]

noncomputable def hits (f : X → Prop) := (Finset.univ.filter f).card

theorem exchange (f : X → Y → Prop) :
    ∑ x, hits (f x) = ∑ y, hits (fun x ↦ f x y) := by
  simp only [hits, Finset.card_filter]
  rw [Finset.sum_comm]

theorem fix (f : X × Y → Prop) (p : ℕ) [Nonempty Y]
    (h : Fintype.card (X × Y) ≤ p * hits f) :
    ∃ y, Fintype.card X ≤ p * hits (fun x ↦ f (x,y)) := by
  obtain ⟨y,_,hy⟩ := Finset.exists_max_image Finset.univ
    (fun z ↦ hits (fun x ↦ f (x,z))) Finset.univ_nonempty
  refine ⟨y,Nat.le_of_mul_le_mul_right ?_ (Fintype.card_pos (α := Y))⟩
  have he : hits f = ∑ z, hits (fun x ↦ f (x,z)) := by
    simp only [hits,Finset.card_filter,Fintype.sum_prod_type]
    rw [Finset.sum_comm]
  rw [Fintype.card_prod,he,Finset.mul_sum] at h
  refine h.trans ?_
  simpa only [Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_comm (Fintype.card Y)] using
    Finset.sum_le_sum (fun z hz ↦ Nat.mul_le_mul_left p (hy z hz))

theorem repeat_count {m : ℕ} (g : Fin m → Prop) :
    hits g ≤ 1 + ∑ z : Fin m × Fin m, if z.1 < z.2 ∧ g z.1 ∧ g z.2 then 1 else 0 := by
  let S := Finset.univ.filter g
  change S.card ≤ _
  by_cases hn : S.Nonempty
  · let i := S.min' hn
    have hi : i ∈ S := S.min'_mem hn
    have hb : (S.erase i).card ≤ (Finset.univ.filter
        (fun z : Fin m × Fin m ↦ z.1 < z.2 ∧ g z.1 ∧ g z.2)).card := by
      apply Finset.card_le_card_of_injOn (fun j ↦ (i,j))
      · intro j hj
        obtain ⟨hne,hj⟩ := Finset.mem_erase.mp hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt_of_le_of_ne (S.min'_le j hj)
          (Ne.symm hne),(Finset.mem_filter.mp hi).2,(Finset.mem_filter.mp hj).2⟩
      · exact fun _ _ _ _ h ↦ congrArg Prod.snd h
    rw [Finset.card_filter,Finset.card_erase_of_mem hi] at hb
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hn,Finset.card_empty]
    omega

def loss (p : ℕ) := (2*p)*(2*p)

theorem twice [Nonempty X] (f : X → Prop) (p : ℕ)
    (h : Fintype.card X ≤ p * hits f) (e : Fin (2*p) → Equiv.Perm X) :
    ∃ i j, i < j ∧ Fintype.card X ≤ loss p * hits (fun x ↦ f (e i x) ∧ f (e j x)) := by
  have hp : 0 < p := Nat.pos_of_ne_zero (by
    intro he
    rw [he,zero_mul] at h
    exact (Fintype.card_pos (α := X)).not_ge h)
  let : NeZero (2*p) := ⟨by omega⟩
  let g := fun (x : X) (z : Fin (2*p) × Fin (2*p)) ↦ z.1 < z.2 ∧ f (e z.1 x) ∧ f (e z.2 x)
  have he (i) : hits (fun x ↦ f (e i x)) = hits f := by
    simp only [hits,Finset.card_filter]
    exact Equiv.sum_comp (e i) (fun x ↦ if f x then 1 else 0)
  have hh : (∑ x, hits (fun i ↦ f (e i x))) ≤ Fintype.card X + hits (fun z : X × _ ↦ g z.1 z.2) := by
    have ht := Finset.sum_le_sum (s := Finset.univ) (fun x _ ↦ repeat_count (fun i ↦ f (e i x)))
    simpa only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one,
      hits,Finset.card_filter,Fintype.sum_prod_type,g] using ht
  rw [exchange (fun x i ↦ f (e i x))] at hh
  simp only [he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_assoc] at hh
  obtain ⟨⟨i,j⟩,hj⟩ := fix (fun z : X × _ ↦ g z.1 z.2) (loss p) (by
    rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,loss,mul_comm (Fintype.card X)]
    exact Nat.mul_le_mul_left _ (by omega))
  simp only [g] at hj
  by_cases hij : i < j
  · exact ⟨i,j,hij,by simpa only [hij,true_and] using hj⟩
  · simp [hij,hits] at hj

theorem normalize {q w a b d : ℕ} (hq : q = 2^w) (ha : b ≤ a) (hw : w ≤ a+b)
    (hd : 0 < d) (hb : d ≤ 2^b) :
    ∃ m : ℕ, m < 2^(2*b) ∧ ((m : ZMod q) * d * 2^(a-b)) = 2^a := by
  obtain ⟨m,hm,he⟩ := Hint.Line.Rank.Project.Rescale.dyadic b d (by
    intro hh
    have := Nat.le_of_dvd hd hh
    rw [pow_succ] at this
    omega)
  refine ⟨m,hm,?_⟩
  have ht : q ∣ 2^(2*b) * 2^(a-b) := by
    rw [hq,← pow_add]
    exact pow_dvd_pow 2 (by omega)
  have hs : (2:ℕ)^a = 2^b * 2^(a-b) := by rw [← pow_add,Nat.add_sub_of_le ha]
  rw [← Nat.cast_mul,← Nat.cast_ofNat,← Nat.cast_pow,← Nat.cast_mul,← Nat.cast_pow,hs,
    ← sub_eq_zero, ← Int.cast_natCast (m*d*2^(a-b)), ← Int.cast_natCast (2^b*2^(a-b)),
    ← Int.cast_sub,ZMod.intCast_zmod_eq_zero_iff_dvd]
  rw [Nat.cast_mul (m*d),Nat.cast_mul (2^b),← sub_mul]
  refine dvd_trans (Int.natCast_dvd_natCast.mpr ht) ?_
  rw [Nat.cast_mul]
  apply mul_dvd_mul_right
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast, Int.cast_natCast,
    he, sub_self]

variable {q n : ℕ} [NeZero q]
local notation "V" => (Fin n → ZMod q)

def bump (u : Fin n) (z : ZMod q) : V := fun i ↦ if i = u then z else 0

structure Box (q n : ℕ) where
  x : (Fin n → ZMod q)
  x' : (Fin n → ZMod q)
  y : (Fin n → ZMod q)
  y' : (Fin n → ZMod q)
  m : ℕ

def fits (u v : Fin n) (a b : ℕ) (D : Box q n) :=
  D.m < 2^(2*b) ∧ ∀ i j, (D.m : ZMod q) * ((D.x' i - D.x i) * (D.y' j - D.y j)) =
    if i = u ∧ j = v then 2^a else 0

def corners (f : X × V × V → Prop) (D : Box q n) (x : X) :=
  (f (x,D.x,D.y) ∧ f (x,D.x',D.y)) ∧ (f (x,D.x,D.y') ∧ f (x,D.x',D.y'))

theorem rectangle [Nonempty X] (f : X × V × V → Prop) (p : ℕ)
    (h : Fintype.card (X × V × V) ≤ p * hits f) (u v : Fin n)
    {w a b : ℕ} (hq : q = 2^w) (ha : b ≤ a) (hw : w ≤ a+b)
    (hb : (2*p)*(2*loss p) ≤ 2^b) :
    ∃ D : Box q n, fits u v a b D ∧ Fintype.card X ≤ loss (loss p) * hits (corners f D) := by
  let U := fun (i : ℕ) ↦ bump u ((i : ZMod q)*2^(a-b))
  let T := fun (j : ℕ) ↦ bump v (j : ZMod q)
  let L := fun i : Fin (2*p) ↦ Equiv.prodCongr (Equiv.refl X)
    (Equiv.prodCongr (Equiv.addRight (U i.val)) (Equiv.refl V))
  let R := fun j : Fin (2*loss p) ↦ Equiv.prodCongr (Equiv.refl X)
    (Equiv.prodCongr (Equiv.refl V) (Equiv.addRight (T j.val)))
  obtain ⟨i,i',hi,hi'⟩ := twice f p h L
  obtain ⟨j,j',hj,hj'⟩ := twice _ _ hi' R
  obtain ⟨⟨x,y⟩,hxy⟩ := fix _ _ hj'
  have hi₀ : i.val < i'.val := hi
  have hj₀ : j.val < j'.val := hj
  obtain ⟨m,hm,he⟩ := normalize hq ha hw
    (Nat.mul_pos (Nat.sub_pos_of_lt hi₀) (Nat.sub_pos_of_lt hj₀))
    ((Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)).trans
      ((Nat.mul_le_mul i'.isLt.le j'.isLt.le).trans hb))
  refine ⟨⟨x+U i.val,x+U i'.val,y+T j.val,y+T j'.val,m⟩,⟨hm,?_⟩,hxy⟩
  intro l t
  rw [Nat.cast_mul,Nat.cast_sub hi₀.le,Nat.cast_sub hj₀.le] at he
  by_cases hl : l = u <;> by_cases ht : t = v <;> simp [U,T,bump,hl,ht]
  exact Eq.trans (by ring) he

end FormalProof4FHE.LWE.GSWOneCircular.IntervalCover.Circuit.Gates.Accept.Grid
