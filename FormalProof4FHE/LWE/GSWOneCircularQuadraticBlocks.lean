import FormalProof4FHE.LWE.GSWOneCircularLines
import FormalProof4FHE.LWE.GSWOneCircularSwitchAverage

/-! # Quadratic incidence blocks for the stored-key Walsh expansion -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Partial.Graph.Layers.Quadratic
open Restriction Prediction Extrapolate Interaction Internal GSWSelfKey
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

section Design
variable {m p n : ℕ} [Fact p.Prime] (hm : m ≤ p^2) (hn : m*p ≤ n)

def x (i : Fin (p^2)) : ZMod p := (Lines.label i).1.val
def y (i : Fin (p^2)) : ZMod p := (Lines.label i).2.val

theorem index_eq {i j : Fin (p^2)} (hx : x i = x j) (hy : y i = y j) : i = j := by
  have h (a b : Fin p) (he : (a.val : ZMod p) = b.val) : a = b := by
    apply Fin.ext
    simpa [ZMod.val_natCast_of_lt a.isLt,ZMod.val_natCast_of_lt b.isLt] using congrArg ZMod.val he
  have hh : Lines.label i = Lines.label j := Prod.ext (h _ _ hx) (h _ _ hy)
  have hi : Fin.cast (sq p) i = Fin.cast (sq p) j := finProdFinEquiv.symm.injective hh
  exact Fin.ext (congrArg (fun z : Fin (p*p) ↦ z.val) hi)

def valAt (i : Fin (p^2)) (a : Fin m) : ZMod p :=
  y i + x (Fin.castLE hm a) * x i + y (Fin.castLE hm a) * x i ^ 2

def vertex (i : Fin (p^2)) (a : Fin m) : Fin n :=
  Fin.castLE hn (finProdFinEquiv (a, ⟨(valAt hm i a).val, (valAt hm i a).val_lt⟩))

def part (i : Fin (p^2)) := Finset.univ.image (vertex hm hn i)

theorem same {i j : Fin (p^2)} {a b : Fin m}
    (h : vertex hm hn i a = vertex hm hn j b) :
    a = b ∧ valAt hm i a = valAt hm j b := by
  have he := finProdFinEquiv.injective (Fin.castLE_injective hn h)
  exact ⟨congrArg Prod.fst he, ZMod.val_injective p (congrArg (fun z ↦ z.2.val) he)⟩

theorem size (i : Fin (p^2)) : (part hm hn i).card = m := by
  rw [part,Finset.card_image_of_injective _ (fun _ _ h ↦ (same hm hn h).1)]
  simp

def design : Blocks n (p^2) m where
  part := part hm hn
  size i := (size hm hn i).ge

theorem distinct {i j : Fin (p^2)} (h : i ≠ j) {a : Fin m}
    (ha : valAt hm i a = valAt hm j a) : x i ≠ x j := by
  intro he
  apply h
  apply index_eq he
  unfold valAt at ha
  rw [he] at ha
  exact add_right_cancel (add_right_cancel ha)

theorem slope {i j : Fin (p^2)} (h : i ≠ j) {a b : Fin m}
    (ha : valAt hm i a = valAt hm j a) (hb : valAt hm i b = valAt hm j b) :
    x (Fin.castLE hm a) - x (Fin.castLE hm b) +
      (y (Fin.castLE hm a) - y (Fin.castLE hm b)) * (x i + x j) = 0 := by
  apply mul_right_cancel₀ (sub_ne_zero.mpr (distinct hm h ha))
  unfold valAt at ha hb
  linear_combination ha - hb

theorem three {i j l : Fin (p^2)} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    {a b : Fin m} (ha : valAt hm i a = valAt hm j a) (hb : valAt hm i b = valAt hm j b)
    (hc : valAt hm i a = valAt hm l a) (hd : valAt hm i b = valAt hm l b) : a = b := by
  have h₁ := slope hm hij ha hb
  have h₂ := slope hm hil hc hd
  have hy : y (Fin.castLE hm a) = y (Fin.castLE hm b) := by
    apply sub_eq_zero.mp
    apply mul_right_cancel₀ (sub_ne_zero.mpr (distinct hm hjl (ha.symm.trans hc)))
    linear_combination h₁ - h₂
  rw [hy,sub_self,zero_mul,add_zero] at h₁
  exact Fin.castLE_injective hm (index_eq (sub_eq_zero.mp h₁) hy)

theorem pair_bound (u v : Fin n) (hne : u ≠ v) :
    (Finset.univ.filter fun i ↦ u ∈ part hm hn i ∧ v ∈ part hm hn i).card ≤ 2 := by
  by_contra! h
  obtain ⟨i,j,l,hi,hj,hl,hij,hil,hjl⟩ := Finset.two_lt_card_iff.mp h
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,part,Finset.mem_image] at hi hj hl
  obtain ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩ := hi
  obtain ⟨⟨c,hc⟩,⟨d,hd⟩⟩ := hj
  obtain ⟨⟨f,hf⟩,⟨g,hg⟩⟩ := hl
  obtain ⟨rfl,ha⟩ := same hm hn hc
  obtain ⟨rfl,hb⟩ := same hm hn hd
  obtain ⟨rfl,hu⟩ := same hm hn hf
  obtain ⟨rfl,hv⟩ := same hm hn hg
  exact hne (congrArg (vertex hm hn i) (three hm hij hil hjl ha.symm hb.symm hu.symm hv.symm))

theorem touches_bound (A : Groups (n.choose 2)) :
    (touches (design hm hn) A).card ≤ 2*A.card := by
  let I := fun c : Triangle.Index n ↦ Finset.univ.filter fun i ↦
    (Half.pair c).1 ∈ part hm hn i ∧ (Half.pair c).2 ∈ part hm hn i
  have he : touches (design hm hn) A = A.biUnion I := by
    ext i
    rw [touches,Finset.mem_filter,Finset.mem_biUnion]
    simp [withinBlock,I,design]
  rw [he]
  refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum (g := fun _ ↦ 2) ?_).trans ?_)
  · intro c _
    apply pair_bound
    obtain ⟨a,b,hab,rfl⟩ := Triangle.covers c
    rw [Half.pair_rank]
    exact hab.ne
  simp [mul_comm]

end Design

open Paired Paired.Averaged

theorem positive (k : ℕ) : 0 < (k+1)^2 := by positivity

def prime (k : ℕ) := Nat.find (Nat.exists_prime_lt_and_le_two_mul _ (positive k).ne')

theorem spec (k : ℕ) :
    Nat.Prime (prime k) ∧ (k+1)^2 < prime k ∧ prime k ≤ 2 * (k+1)^2 :=
  Nat.find_spec (Nat.exists_prime_lt_and_le_two_mul _ (positive k).ne')

instance (k : ℕ) : Fact (prime k).Prime := ⟨(spec k).1⟩

theorem encodes (k : ℕ) : cubic k ≤ prime k ^ 2 := by
  refine le_trans ?_ (Nat.pow_le_pow_left (spec k).2.1.le 2)
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by omega) (by decide : 3 ≤ 2*2)

theorem fits (k : ℕ) : cubic k * prime k ≤ dimension k := by
  refine (Nat.mul_le_mul_left _ (spec k).2.2).trans ?_
  rw [← Interaction.size,sourceDimension,scale,cubic]
  exact le_of_eq (by ring)

def family (k : ℕ) :=
  checks (design (encodes k) (fits k))

theorem miss_bound (k : ℕ) (z : Flags (dimension k)) :
    (misses (family k) z).card ≤ 2*(edgesOf z).card :=
  (Finset.card_le_card (Paired.subset _ _)).trans (touches_bound (encodes k) (fits k) _)

noncomputable def far (k : ℕ) (f : Flags (dimension k) → ℝ) :=
  tail (family k) (fun z ↦ if (k+1)^2 < 2*(edgesOf z).card then f z else 0) (prime k)

theorem truncate (k : ℕ) (f : Flags (dimension k) → ℝ) :
    tail (family k) f (prime k) = far k f := by
  unfold far tail
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  have ht := (spec k).2.1.trans_le ((Finset.mem_filter.mp hz).2.trans (miss_bound k z))
  simp only [ite_eq_left ht]

theorem uniform {P : Polynomial ℕ} (hl : Hard cubic) (D : ∀ k, ViewObserver k) (hd : Small D P) :
    ∃ ε : ℕ → ℝ, negligible (fun k ↦ ENNReal.ofReal (ε k)) ∧
      ∀ k (x : Flags (dimension k)),
        |edgeGap k (D k) Parity.emptyBits - far k (shiftedCoeff k (D k) x)| ≤ ε k := by
  obtain ⟨b,hb,h⟩ := Partial.uniform P hl
  refine ⟨fun k ↦ ((2*(2*(k+1)^2)+1 : ℕ) : ℝ) * b k,?_,?_⟩
  · refine negligible_of_le ?_ (negligible_polynomial_mul hb (2*(2*(Polynomial.X+1)^2)+1))
    intro k
    rw [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_mul,Polynomial.eval_pow,
      Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_ofNat,Polynomial.eval_one,
      ← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  intro k x
  have hb0 : 0 ≤ b k := by
    let c := family k ⟨0, pow_pos (spec k).1.pos 2⟩
    exact (Finset.expect_nonneg fun _ _ ↦ abs_nonneg _).trans
      (h k _ (hd k) c.layout Parity.emptyBits _ c.complete)
  have hg (c : Check (dimension k) (cubic k)) (u : Flags (dimension k)) :
      (𝔼 t, |transform (shiftedCoeff k (D k) x) (Parity.combine u (cut c t))|) ≤ b k := by
    have he (v : Flags (dimension k)) :
        |transform (shiftedCoeff k (D k) x) v| =
          |transform (coefficient (edgeGap k (D k))) v| := by
      rw [transformed,transform,inversion]
      rcases Parity.unit v x with hv|hv <;> simp [hv]
    simp only [he,shifted]
    exact h k _ (hd k) c.layout u _ c.complete
  have hh := Layers.bound (family k) (shiftedCoeff k (D k) x) (spec k).1.pos le_rfl hb0
    (fun i ↦ hg _)
  have he : (∑ z, shiftedCoeff k (D k) x z) = edgeGap k (D k) Parity.emptyBits := by
    simpa [transform,Parity.walsh,Parity.bitSign,Parity.emptyBits] using
      transformed (D k) x Parity.emptyBits
  rw [he,truncate] at hh
  refine hh.trans (mul_le_mul_of_nonneg_right ?_ hb0)
  exact_mod_cast Nat.add_le_add_right (Nat.mul_le_mul_left 2 (spec k).2.2) 1

theorem circular_iff {P : Polynomial ℕ} (hl : Hard cubic)
    (D : ∀ k, ViewObserver k) (hd : Small D P) (ref : ∀ k, Flags (dimension k)) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal |far k (shiftedCoeff k (D k) (ref k))|) := by
  obtain ⟨ε,hε,h⟩ := uniform hl D hd
  have he (k : ℕ) :
      |advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k) -
        (|far k (shiftedCoeff k (D k) (ref k))|)| ≤ ε k := by
    rw [← origin_sum,origin_value]
    exact (abs_abs_sub_abs_le _ _).trans (h k _)
  constructor
  · intro hx
    refine negligible_of_le ?_ (negligible_ofReal_add hx hε)
    intro k
    exact ENNReal.ofReal_le_ofReal (by linarith [(abs_le.mp (he k)).1])
  · intro hx
    refine negligible_of_le ?_ (negligible_ofReal_add hx hε)
    intro k
    exact ENNReal.ofReal_le_ofReal (by linarith [(abs_le.mp (he k)).2])

theorem far_bound (k : ℕ) (f : Flags (dimension k) → ℝ) (δ : ℝ)
    (hp : 0 ≤ δ) (h : ∀ a, |transform f a| ≤ δ) :
    |far k f| ≤ ((2*(2*(k+1)^2)+2 : ℕ) : ℝ) * δ := by
  have ht := Layers.bound (family k) f (spec k).1.pos le_rfl hp
    (fun _ _ ↦ Finset.expect_le Finset.univ_nonempty fun _ _ ↦ h _)
  rw [truncate] at ht
  have hz : |∑ z, f z| ≤ δ := by
    simpa [transform,Parity.walsh,Parity.bitSign,Parity.emptyBits] using h Parity.emptyBits
  have he : ((2*prime k+1 : ℕ):ℝ) * δ ≤ ((2*(2*(k+1)^2)+1 : ℕ):ℝ) * δ :=
    mul_le_mul_of_nonneg_right (by
      exact_mod_cast Nat.add_le_add_right (Nat.mul_le_mul_left 2 (spec k).2.2) 1) hp
  apply abs_le.mpr
  have h₁ := abs_le.mp (ht.trans he)
  have h₂ := abs_le.mp hz
  push_cast at h₁ ⊢
  constructor <;> linarith

theorem approximation (k : ℕ) (f a : Flags (dimension k) → ℝ) (δ : ℝ)
    (hp : 0 ≤ δ) (hs : ∀ z, (k+1)^2 < 2*(edgesOf z).card → a z = 0)
    (ha : ∀ u, |transform f u - transform a u| ≤ δ) :
    |far k f| ≤ ((2*(2*(k+1)^2)+2 : ℕ) : ℝ) * δ := by
  have he : far k f = far k (fun z ↦ f z - a z) := by
    unfold far
    congr 1
    funext z
    by_cases hz : (k+1)^2 < 2*(edgesOf z).card
    · simp [hz,hs z hz]
    simp [hz]
  rw [he]
  refine far_bound k _ δ hp fun u ↦ ?_
  simpa only [transform,mul_sub,Finset.sum_sub_distrib] using ha u

theorem secure_of_approximation {P : Polynomial ℕ} (hl : Hard cubic)
    (D : ∀ k, ViewObserver k) (hd : Small D P) (ref : ∀ k, Flags (dimension k))
    (a : ∀ k, Flags (dimension k) → ℝ) (δ : ℕ → ℝ)
    (hp : ∀ k, 0 ≤ δ k) (hδ : negligible (fun k ↦ ENNReal.ofReal (δ k)))
    (hs : ∀ k z, (k+1)^2 < 2*(edgesOf z).card → a k z = 0)
    (ha : ∀ k u, |(Parity.walsh u (ref k) : ℝ) * edgeGap k (D k) u - transform (a k) u| ≤ δ k) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) := by
  apply (circular_iff hl D hd ref).mpr
  refine negligible_of_le ?_ (negligible_polynomial_mul hδ (2*(2*(Polynomial.X+1)^2)+2))
  intro k
  rw [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_ofNat,Polynomial.eval_one,
    ← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (approximation k _ (a k) (δ k) (hp k) (hs k)
    (fun u ↦ by rw [transformed]; exact ha k u))

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Partial.Graph.Layers.Quadratic
