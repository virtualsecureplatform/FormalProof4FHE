import FormalProof4FHE.LWE.GSWOneCircularSummaryPairsSecurity

/-! # Packing blocks by affine lines over a prime field -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.FieldBlocks
open Filter
open PairPacking (Meets Packing)

section

variable {n m q : ℕ} [Fact (Nat.Prime q)]
local notation "K" => ZMod q
local notation "Point" => Fin m × ZMod q
local notation "Label" => ZMod q × ZMod q
variable (u : Fin m ↪ ZMod q) (e : (Fin m × ZMod q) ↪ Fin n)

def point (p : Label) (i : Fin m) : Point := (i,p.1 * u i + p.2)

def points (p : Label) : Fin m ↪ Fin n :=
  ⟨fun i ↦ e (point u p i),fun _ _ h ↦ congrArg Prod.fst (e.injective h)⟩

def line (p : Label) := Finset.univ.map (points u e p)

theorem unique {p r : Label} {i j : Fin m} (h : i ≠ j)
    (hi : point u p i = point u r i) (hj : point u p j = point u r j) : p = r := by
  have ha : p.1 * u i + p.2 = r.1 * u i + r.2 := congrArg Prod.snd hi
  have hb : p.1 * u j + p.2 = r.1 * u j + r.2 := congrArg Prod.snd hj
  have he : p.1 * (u i - u j) = r.1 * (u i - u j) := by
    rw [mul_sub,mul_sub]
    linear_combination ha - hb
  have hs := mul_right_cancel₀ (sub_ne_zero.mpr (u.injective.ne h)) he
  rw [hs] at ha
  exact Prod.ext hs (add_left_cancel ha)

theorem through {i j : Fin m} (h : i ≠ j) (a b : K) :
    ∃ p : Label, e (i,a) ∈ line u e p ∧ e (j,b) ∈ line u e p := by
  let w := (a-b) / (u i-u j)
  let p : Label := (w,a-w*u i)
  have ht : w * (u i-u j) = a-b := div_mul_cancel₀ _ (sub_ne_zero.mpr (u.injective.ne h))
  refine ⟨p,Finset.mem_map.mpr ⟨i,Finset.mem_univ _,?_⟩,Finset.mem_map.mpr ⟨j,Finset.mem_univ _,?_⟩⟩
  · exact congrArg e (Prod.ext rfl (show w*u i + (a-w*u i) = a by ring))
  exact congrArg e (Prod.ext rfl (show w*u j + (a-w*u i) = b by linear_combination -ht))

theorem pack : Packing (line u e) m := by
  refine ⟨fun p ↦ by simp [line],?_⟩
  intro p r i j h hi hj hi' hj'
  obtain ⟨x,_,rfl⟩ := Finset.mem_map.mp hi
  obtain ⟨y,_,rfl⟩ := Finset.mem_map.mp hj
  obtain ⟨x',_,hx⟩ := Finset.mem_map.mp hi'
  obtain ⟨y',_,hy⟩ := Finset.mem_map.mp hj'
  have ex : point u p x = point u r x' := e.injective hx.symm
  have ey : point u p y = point u r y' := e.injective hy.symm
  have hx' : x = x' := congrArg Prod.fst ex
  have hy' : y = y' := congrArg Prod.fst ey
  subst x' y'
  exact unique u (fun hxy ↦ h (congrArg (points u e p) hxy)) ex ey

end

section

variable {n m : ℕ}

theorem prime (hp : 0 < m) (hs : 2*m^2 ≤ n) :
    ∃ q : ℕ, Nat.Prime q ∧ m ≤ q ∧ m*q ≤ n ∧ n < 2*(m*q) := by
  let a := n / (2*m)
  have hd : 0 < 2*m := by positivity
  have ha : m ≤ a := (Nat.le_div_iff_mul_le hd).mpr (by nlinarith)
  obtain ⟨q,hq,h₁,h₂⟩ := Nat.exists_prime_lt_and_le_two_mul a (by omega)
  refine ⟨q,hq,ha.trans h₁.le,?_,?_⟩
  · have h : 2*m*a ≤ n := Nat.mul_div_le _ _
    nlinarith
  have h : n < q*(2*m) := (Nat.div_lt_iff_lt_mul hd).mp h₁
  nlinarith

theorem lines (hp : 0 < m) (hs : 2*m^2 ≤ n) :
    ∃ q : ℕ, Nat.Prime q ∧ m ≤ q ∧ m*q ≤ n ∧ n < 2*(m*q) ∧
      ∃ H : Fin (q^2) → Finset (Fin n), Packing H m := by
  obtain ⟨q,hq,hm,hn,hg⟩ := prime hp hs
  let _ : Fact (Nat.Prime q) := ⟨hq⟩
  obtain ⟨u⟩ := Function.Embedding.nonempty_of_card_le (α := Fin m) (β := ZMod q)
    (by simpa only [Fintype.card_fin,ZMod.card] using hm)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin m × ZMod q) (β := Fin n)
    (by simpa only [Fintype.card_prod,Fintype.card_fin,ZMod.card] using hn)
  let b : Fin (q^2) ≃ ZMod q × ZMod q := Fintype.equivOfCardEq
    (by rw [Fintype.card_fin,Fintype.card_prod,ZMod.card,sq])
  have ht := pack u e
  exact ⟨q,hq,hm,hn,hg,fun i ↦ line u e (b i),fun i ↦ ht.1 _,fun i j x y h ha hb hc hd ↦
    b.injective (ht.2 (b i) (b j) x y h ha hb hc hd)⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.FieldBlocks
