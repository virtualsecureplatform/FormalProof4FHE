import FormalProof4FHE.LWE.GSWOneCircularExactColumnsSecurity

/-! # Separation of binary strings by exact random inner products -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ExactProjection
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open TFHE.NoiseBounds
open Mini.Remix (atRoot smaller)
open NativeTriangle (DimFamily)
open Recycle (rows encode)

open VectorOnly (useRange)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open GSWQuadraticPreimageGSW
open PhaseContinuity (Near stable)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open ScaledProduct (Feasible Short)

open ExactColumns (clean evaluate)
open PrecisionGates (twoWidths)
open AnchoredHint (shortRange)
open LeftoverHash (binarySubsetSum)
open Mini.Remix (index_negligible)

/-! ## An exact random projection separates binary labels -/

section

variable {p d c r : ℕ} [NeZero p]
local notation "Keys" => Bits d
local notation "Seed" => Fin d → Fin c → ZMod p
local notation "Label" => Fin c → ZMod p
local notation "hit" h:arg => (if h then (1:ℝ) else 0)

theorem pair (s t : Keys) (h : s ≠ t) :
    (𝔼 A : Seed, hit (binarySubsetSum A s = binarySubsetSum A t)) ≤ 1 / (p:ℝ)^c := by
  have hp := NeZero.pos p
  have hx := LeftoverHash.binarySubsetSum_isTwoUniversal (G := Label) s t h
  rw [Fintype.card_fun (α := Fin c),Fintype.card_fin,ZMod.card] at hx
  rw [Fintype.expect_eq_sum_div_card,Finset.sum_boole,div_le_div_iff₀
    (by positivity) (by positivity),one_mul]
  exact_mod_cast hx

def Unique {X Y : Type} (f : X → Y) (s : X) : Prop :=
  ∀ t, f s = f t → s = t

theorem one (s : Keys) :
    (𝔼 A : Seed, hit (¬Unique (binarySubsetSum A) s)) ≤ 2^d / (p:ℝ)^c := by
  let f (A : Seed) (t : Keys) := hit (s ≠ t ∧ binarySubsetSum A s = binarySubsetSum A t)
  have hh (A : Seed) : hit (¬Unique (binarySubsetSum A) s) ≤ ∑ t, f A t := by
    have hn (t : Keys) (_ : t ∈ Finset.univ) : 0 ≤ f A t := by unfold f; split <;> norm_num
    split
    · rename_i h
      unfold Unique at h
      push Not at h
      obtain ⟨t,ht,hn'⟩ := h
      exact le_trans (by simp [f,ht,hn']) (Finset.single_le_sum hn (Finset.mem_univ t))
    exact Finset.sum_nonneg hn
  refine (Finset.expect_le_expect (fun A _ ↦ hh A)).trans ?_
  rw [Finset.expect_sum_comm]
  refine le_trans (b := ∑ _ : Keys, 1 / (p:ℝ)^c) (Finset.sum_le_sum ?_) ?_
  · intro t _
    by_cases h : s = t
    · simp only [f,h,ne_eq,not_true_eq_false,false_and,ite_false,
        Finset.expect_const Finset.univ_nonempty]
      positivity
    simpa only [f,ne_eq,h,not_false_eq_true,true_and] using pair (p := p) (c := c) s t h
  simp [Bits,div_eq_mul_inv]

theorem all :
    (𝔼 A : Seed, hit (¬Function.Injective (binarySubsetSum A))) ≤
        2^d * 2^d / (p:ℝ)^c := by
  have hh (A : Seed) : hit (¬Function.Injective (binarySubsetSum A)) ≤
      ∑ s, hit (¬Unique (binarySubsetSum A) s) := by
    have hn (s : Keys) (_ : s ∈ Finset.univ) : 0 ≤ hit (¬Unique (binarySubsetSum A) s) := by
      split <;> norm_num
    split
    · rename_i h
      have hb : ¬∀ s, Unique (binarySubsetSum A) s := fun h₀ ↦ h (fun {s t} he ↦ h₀ s t he)
      obtain ⟨s,hs⟩ := not_forall.mp hb
      exact le_trans (by simp [hs]) (Finset.single_le_sum hn (Finset.mem_univ s))
    exact Finset.sum_nonneg hn
  refine (Finset.expect_le_expect (fun A _ ↦ hh A)).trans ?_
  rw [Finset.expect_sum_comm]
  refine le_trans (Finset.sum_le_sum (fun s _ ↦ one (p := p) (c := c) s)) ?_
  simp [← mul_div_assoc]

end

/-! ## Reading the exact columns of an ordinary sample -/

section

variable {p d c r : ℕ} [NeZero p]
local notation "P" => ZMod p
local notation "Keys" => Bits d
local notation "Seed" => Fin d → Fin c → ZMod p
local notation "table" => Fin r → Fin d → ZMod p

def project (a : Fin c ↪ Fin r) (Y : table) : Seed := fun i j ↦ Y (a j) i

theorem average (a : Fin c ↪ Fin r) (F : (Seed) → ℝ) :
    (𝔼 Y : table, F (project a Y)) = 𝔼 A : Seed, F A := by
  let g (A : Seed) : table := fun j i ↦ Function.extend a (A i) 0 j
  apply AnchoredHint.translated_mean (project a) g _ F
  intro X Y
  funext i j
  change X (a j) i + Function.extend a (Y i) 0 (a j) = X (a j) i + Y i j
  rw [a.injective.extend_apply]

def select (a : Fin c ↪ Fin r) (i : Fin c) : Option (Fin r) := some (a i)

omit [NeZero p] in
theorem read (a : Fin c ↪ Fin r) (s : Keys) (Y : table) (b : Fin r → P) :
    (fun i ↦ (clean (select a) s (rows Y,b)).2 (a i)) = binarySubsetSum (project a Y) s := by
  funext i
  have ht : ∃ l, select a l = some (a i) := ⟨i,rfl⟩
  simp only [clean,ite_eq_left ht,vecMul,dotProduct,binarySubsetSum,Finset.sum_apply,ite_apply,
    Pi.zero_apply]
  exact Finset.sum_congr rfl (fun j _ ↦ by
    cases hj : s j <;> simp [binaryEmbed,hj]
    rfl)

end

section

variable (m : DimFamily) (k : ℕ) {c : ℕ}
local notation "Keys" => Bits (m.len k)
local notation "coin" => Associated.Coins m k
local notation "slots" => Fin (Nat.choose (m.len k) 2)
local notation "P" => ZMod (modulus (atRoot k))
local notation "Seed" => Fin (m.len k) → Fin c → ZMod (modulus (atRoot k))
local notation "low" s:arg r:arg => Associated.build m k s false r

def output (a : Fin c ↪ slots) (r : coin) (s : Keys) (i : Fin c) : P :=
  (clean (select a) s (low s r)).2 (a i)

theorem display (a : Fin c ↪ slots) (r : coin) :
    output m k a r = binarySubsetSum (project a r.2) := by
  funext s
  have hh := read a s r.2 ((low s r).2)
  exact hh

theorem law (a : Fin c ↪ slots) (F : (Keys → Fin c → P) → ℝ) :
    (𝔼 r : coin, F (output m k a r)) = 𝔼 A : Seed, F (binarySubsetSum A) := by
  rw [NativePad.avg_prod]
  simp only [display,average a (fun A ↦ F (binarySubsetSum A)),
    Finset.expect_const Finset.univ_nonempty]

end

/-! ## Exact measurements at twice the width of the modulus -/

section

local notation "m" => useRange shortRange
local notation "d" i:arg => DimFamily.len (useRange shortRange) i
local notation "p" i:arg => modulus (atRoot i)
local notation "keys" i:arg => Bits (DimFamily.len (useRange shortRange) i)
local notation "coin" i:arg => Associated.Coins (useRange shortRange) i
local notation "slots" i:arg => Fin (Nat.choose (DimFamily.len (useRange shortRange) i) 2)
local notation "hit" h:arg => (if h then (1:ℝ) else 0)
local notation "showing" i:arg a:arg r:arg => output (useRange shortRange) i a r

theorem space (i : ℕ) (hi : atRoot i ≤ i) : 5 ≤ (d i).choose 2 := by
  rw [VectorOnly.size_eq_inner _ _ hi]
  refine le_trans (b := Nat.choose 4 2) (by decide) (Nat.choose_le_choose _ ?_)
  change 4 ≤ twoWidths (atRoot i)
  unfold twoWidths atRoot
  refine le_trans (b := 2 * 2^2) (by decide) (Nat.mul_le_mul_left _ ?_)
  exact Nat.pow_le_pow_left (by omega) _

theorem size_of_keys (i : ℕ) (hi : atRoot i ≤ i) : (2:ℝ)^(d i) = ((p i : ℕ):ℝ)^2 := by
  rw [VectorOnly.size_eq_inner _ _ hi]
  change (2:ℝ)^(twoWidths (atRoot i)) = ((p i : ℕ):ℝ)^2
  unfold modulus twoWidths
  rw [mul_comm,pow_mul]
  push_cast
  rfl

theorem at_three (i : ℕ) (hi : atRoot i ≤ i) (a : Fin 3 ↪ slots i) (s : keys i) :
    (𝔼 r : coin i, hit (¬Unique (showing i a r) s)) ≤
      1/((p i:ℕ):ℝ) := by
  rw [law m i a (fun f ↦ hit (¬Unique f s))]
  have hh := one («p» := p i) (c := 3) s
  refine hh.trans ?_
  rw [size_of_keys i hi]
  have hp := NeZero.pos (p i)
  field_simp
  exact le_rfl

theorem at_five (i : ℕ) (hi : atRoot i ≤ i) (a : Fin 5 ↪ slots i) :
    (𝔼 r : coin i, hit (¬Function.Injective (showing i a r))) ≤
      1/((p i:ℕ):ℝ) := by
  rw [law m i a (fun f ↦ hit (¬Function.Injective f))]
  refine le_trans (all («p» := p i) («d» := d i) (c := 5)) ?_
  rw [size_of_keys i hi]
  have hp := NeZero.pos (p i)
  field_simp
  exact le_rfl

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

theorem union {c : ℕ} (i : ℕ) (H : (coin i) → (Fin c ↪ slots i) → Prop)
    [∀ r a, Decidable (H r a)]
    (hh : ∀ a, (𝔼 r : coin i, hit (H r a)) ≤ 1/((p i:ℕ):ℝ)) :
    (𝔼 r : coin i, hit (∃ a, H r a)) ≤
        ((((size^2)^c : Polynomial ℕ).eval i : ℕ) : ℝ) * (1/2:ℝ)^(atRoot i) := by
  have step (r : coin i) : hit (∃ a, H r a) ≤ ∑ a, hit (H r a) := by
    have hn (a) (_ : a ∈ Finset.univ) : 0 ≤ hit (H r a) := by split <;> norm_num
    split
    · rename_i hx
      obtain ⟨a,ha⟩ := hx
      exact le_trans (by simp [ha]) (Finset.single_le_sum hn (Finset.mem_univ a))
    exact Finset.sum_nonneg hn
  refine (Finset.expect_le_expect (fun r _ ↦ step r)).trans ?_
  rw [Finset.expect_sum_comm]
  refine le_trans (Finset.sum_le_sum (fun a _ ↦ hh a)) ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have hc : Fintype.card (Fin c ↪ slots i) ≤ ((size^2)^c : Polynomial ℕ).eval i := by
    refine (Fintype.card_le_of_injective _ Function.Embedding.coe_injective).trans ?_
    simp only [Fintype.card_fun,Fintype.card_fin,Polynomial.eval_pow,size_eq]
    exact Nat.pow_le_pow_left ((Nat.choose_le_pow _ 2).trans
      (Nat.pow_le_pow_left ((useRange shortRange).upper i) _)) c
  apply mul_le_mul (Nat.cast_le.mpr hc) _ (by positivity) (by positivity)
  unfold modulus
  push_cast
  rw [div_pow,one_pow]
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) (by unfold scale; nlinarith))

noncomputable def failures {c : ℕ} (i : ℕ) (H : (coin i) → (Fin c ↪ slots i) → Prop)
    [∀ r a, Decidable (H r a)] :=
  𝔼 r : coin i, hit (∃ a, H r a)

theorem rare {c : ℕ} (H : ∀ i, (coin i) → (Fin c ↪ slots i) → Prop)
    [∀ i r a, Decidable (H i r a)]
    (h : ∀ i, atRoot i ≤ i → ∀ a, (𝔼 r : coin i, hit (H i r a)) ≤ 1/((p i:ℕ):ℝ)) :
    negligible (fun i ↦ ENNReal.ofReal (failures i (H i))) := by
  refine negligible_of_eventuallyLE ?_ (scaled ((size^2)^c)
    (index_negligible DiscreteGaussianTail.half_pow_negligible))
  filter_upwards [smaller] with i hi
  apply ENNReal.ofReal_le_ofReal
  exact union i (H i) (h i hi)

theorem all_five :
    negligible (fun i ↦ ENNReal.ofReal (failures i
      (fun r (a : Fin 5 ↪ slots i) ↦ ¬Function.Injective (showing i a r)))) :=
  rare (c := 5) (fun i r a ↦ ¬Function.Injective (showing i a r)) at_five

theorem all_three (s : ∀ i, keys i) :
    negligible (fun i ↦ ENNReal.ofReal (failures i
      (fun r (a : Fin 3 ↪ slots i) ↦ ¬Unique (showing i a r) (s i)))) :=
  rare (c := 3) (fun i r a ↦ ¬Unique (showing i a r) (s i)) (fun i hi a ↦ at_three i hi a (s i))

end

end FormalProof4FHE.LWE.GSWOneCircular.ExactProjection
