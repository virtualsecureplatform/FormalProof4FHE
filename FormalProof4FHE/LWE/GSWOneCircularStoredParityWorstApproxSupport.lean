import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstApproxLevel
import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPriorMass
import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingDoubleSystem

/-! # Approximate agreement on the actual hidden GSW pair columns -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Approx
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open TFHE.NoiseBounds

section

open GSWQuadraticPreimageGSW
open Tangent Tangent.Clique.Direct.Reorder.Block.Fixed
open Restriction
variable (k : ℕ) {r : ℕ → ℕ} (e : LayoutAt r k)
local notation "g" => native k
local notation "pp" => publicSamples k
local notation "aff" => Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.phase
local notation "mag" => LatticeCrypto.centeredRepr
def column (i j : Fin (r k)) (l : Fin (scale k ^ 2)) : Fin (count k) :=
  Fin.natAdd (publicSamples k) (selfKeyColumn (e (.inl i)) (e (.inl j)).succ l)

theorem column_entry (s : Bits (r k)) (i j : Fin (r k)) (h : i ≠ j) (l : Fin (scale k ^ 2)) :
    (Worst.internal k e s).2 (column k e i j l) =
      -((2:ZMod (modulus k))^l.val * (binaryEmbed s i * binaryEmbed s j)) := by
  change Restriction.internal e g pp s (column k e i j l) = _
  rw [← Orbit.phase]
  simp [Orbit.spread,column,fullLayout,selfKeyLayout,encryptedIndex,
    Orbit.scalar,h,Triangle.signal_slot,TFHE.Gadget.Base.gadget,native]

/-- We test one orientation of each unordered pair at a single level.
Public columns and all remaining controls can be left out of the test. -/
def closeOnPairs (l : Fin (scale k ^ 2)) (B : ℕ) (t : HalfAt r k) (s : Bits (r k)) : Prop :=
  ∀ i j, i < j → (mag ((Worst.internal k e s).2 (column k e i j l) -
    aff g pp t s (column k e i j l))).natAbs ≤ B

theorem pair_products {S : Finset (Bits (r k))} {B : ℕ} {t : HalfAt r k}
    {l : Fin (scale k ^ 2)} (hs : ∀ s ∈ S, closeOnPairs k e l B t s) :
    Pairs S (modulus k) (2 ^ l.val) B := by
  intro i j hij
  let u := column k e i j l
  let c := (-t.2 u,fun m ↦ t.1 m u)
  refine ⟨_,⟨c,rfl⟩,?_⟩
  intro x
  have hc : form S c x = -(aff g pp t x.val u) := by
    change _ = -(t.2 u - (binaryEmbed x.val ᵥ* t.1) u)
    simp only [form,coord,c,vecMul,dotProduct,neg_sub]
    rw [sub_eq_add_neg,add_comm]
    congr 1
    exact Finset.sum_congr rfl (fun _ _ ↦ mul_comm _ _)
  have hh := hs x.val x.property i j hij
  rw [column_entry k e _ _ _ hij.ne,← LatticeCrypto.centeredRepr_natAbs_neg,neg_sub,sub_neg_eq_add,
    add_comm] at hh
  rw [hc,sub_neg_eq_add,Nat.cast_pow,Nat.cast_ofNat]
  exact hh

end

/-! ## Approximate affine support at the fresh GSW parameters

The polynomial slack in the noise-to-modulus ratio covers the errors in
the counting argument for every fixed choice of the accuracy parameter. -/

section

open Tangent.Clique.Direct.Flip.Original (size size_eq)
variable {r : ℕ → ℕ}
noncomputable def capacity : Polynomial ℕ := (2 : Polynomial ℕ)*(size+1)+2

theorem capacity_eq (k : ℕ) : capacity.eval k = 2*(dimension k+1)+2 := by
  simp only [capacity,Polynomial.eval_mul,Polynomial.eval_add,size_eq,Polynomial.eval_one,
    Polynomial.eval_ofNat]

theorem half_growth (L : Polynomial ℕ) :
    ∀ᶠ k in atTop, L.eval k ≤ 2 ^ (scale k / 2) := by
  filter_upwards [eventually_polynomial_lt (L^2)] with k h
  rw [Polynomial.eval_pow] at h
  have ht : (2:ℕ)^k ≤ (2 ^ (scale k / 2))^2 := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by unfold scale; omega)
  by_contra! he
  exact (not_lt_of_ge (Nat.pow_le_pow_left he.le 2)) (h.trans_le ht)

/-- A uniform estimate for both the native and reduced moduli. -/
theorem window (t : ℕ) (ht : 0 < t) (F : Polynomial ℕ) :
    ∀ᶠ k in atTop, ∀ {n q a u : ℕ} [NeZero q] {S : Finset (Bits n)},
      n ≤ dimension k → 0 < a → 2^(scale k / 2)*a ≤ q → 2^(scale k / 2)*u ≤ a →
      Pairs S q a (F.eval k * u) → t * S.card ≤ (t+1)*(n+1) := by
  filter_upwards [half_growth (capacity^(t+1)),
    half_growth ((2 : Polynomial ℕ)*(capacity*(capacity^t * F)))] with k hc hf
  intro n q a u _ S hn ha hq hu h
  rw [Polynomial.eval_pow] at hc
  simp only [Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_ofNat] at hf
  refine single_level h ht (P := capacity.eval k) ?_
    ((Nat.mul_le_mul_right _ hc).trans hq) ?_ ha
  · rw [capacity_eq]; omega
  · simpa only [mul_assoc] using (Nat.mul_le_mul_right u hf).trans hu

/-- A level halfway between the fresh radius and the modulus on a log scale. -/
def middle (k : ℕ) : Fin (scale k ^ 2) :=
  ⟨scale k ^ 2 - scale k + scale k / 2,by
    have hs : scale k ≤ scale k ^ 2 := by unfold scale; nlinarith
    have hp : 0 < scale k := Nat.succ_pos _
    omega⟩

theorem middle_power (k : ℕ) (hk : 1 ≤ k) :
    2^(middle k).val = 2^(scale k / 2) * wideRadius k := by
  have hr : 2^(scale k ^ 2 - scale k) = wideRadius k := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 ^ scale k by positivity)
    rw [radius_eq k hk,← pow_add,Nat.add_sub_of_le (by unfold scale; nlinarith)]
    unfold modulus
    rfl
  simp only [middle,pow_add,hr,mul_comm]

theorem middle_range (k : ℕ) (hk : 1 ≤ k) :
    2^(scale k / 2)*2^(middle k).val ≤ modulus k := by
  rw [middle_power k hk,← mul_assoc,← pow_add,← radius_eq k hk]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))

noncomputable def agreement (k : ℕ) (e : LayoutAt r k) (B : ℕ) (t : HalfAt r k) :=
  Finset.univ.filter (closeOnPairs k e (middle k) B t)

/-- Uniform in all hidden dimensions, layouts and affine tables. -/
theorem agreement_bound (t : ℕ) (ht : 0 < t) (F : Polynomial ℕ) :
    ∀ᶠ k in atTop, ∀ {d : ℕ → ℕ} (e : LayoutAt d k) (z : HalfAt d k),
      t * (agreement k e (F.eval k * wideRadius k) z).card ≤ (t+1)*(d k+1) := by
  filter_upwards [window t ht F,eventually_ge_atTop 1] with k h hk
  intro d e z
  have hn := Fintype.card_congr e
  simp only [Fintype.card_sum,Fintype.card_fin] at hn
  refine h (q := modulus k) (a := 2^(middle k).val) (u := wideRadius k)
    (by omega) (by positivity) (middle_range k hk) (middle_power k hk).symm.le ?_
  exact pair_products k e (t := z) fun s hs ↦ (Finset.mem_filter.mp hs).2

noncomputable def menu (k : ℕ) (e : LayoutAt r k) (B : ℕ) {m : ℕ}
    (z : Fin m → HalfAt r k) :=
  Finset.univ.biUnion fun i ↦ agreement k e B (z i)

theorem menu_bound (F : Polynomial ℕ) :
    ∀ᶠ k in atTop, ∀ {d : ℕ → ℕ} (e : LayoutAt d k) {m : ℕ} (z : Fin m → HalfAt d k),
      (menu k e (F.eval k * wideRadius k) z).card ≤ m * (2*(d k+1)) := by
  filter_upwards [agreement_bound 1 (by decide) F] with k h
  intro d e m z
  refine Finset.card_biUnion_le.trans ?_
  have hu (i : Fin m) : (agreement k e (F.eval k * wideRadius k) (z i)).card ≤ 2*(d k+1) := by
    simpa only [one_mul] using h e (z i)
  simpa using Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) ↦ hu i)

/-- Selection can depend on the hidden secret, and the table family need
not be computable. The error tolerance is a polynomial multiple of the radius. -/
theorem menu_mass {P : Polynomial ℕ} {E : ∀ j, LayoutAt r j}
    {μ : ∀ j, ProbComp (Bits (r j))} (h : priorHardAt P E μ) (F M : Polynomial ℕ)
    (z : ∀ j, Fin (M.eval j) → HalfAt r j) :
    negligible (fun j ↦ ENNReal.ofReal
      (mass (r := r) j (μ j) (menu j (E j) (F.eval j * wideRadius j) (z j)))) := by
  let S (j : ℕ) := menu j (E j) (F.eval j * wideRadius j) (z j)
  let L := M * ((2 : Polynomial ℕ)*(size+1))
  let T (j : ℕ) := if (S j).card ≤ L.eval j then S j else ∅
  have hT (j : ℕ) : (T j).card ≤ L.eval j := by
    unfold T
    split
    · assumption
    · simp
  refine negligible_of_eventuallyLE ?_ (small_mass h L T hT)
  filter_upwards [menu_bound F] with j hj
  have hn := Fintype.card_congr (E j)
  simp only [Fintype.card_sum,Fintype.card_fin] at hn
  have hl : (S j).card ≤ L.eval j := by
    simp only [L,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_ofNat,
      Polynomial.eval_one,size_eq]
    exact (hj (E j) (z j)).trans (Nat.mul_le_mul_left _ (by omega))
  rw [show T j = S j by simp [T,hl]]

local notation "aff" => Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.phase

/-- After subtracting the common mask term, the two phase vectors can agree
coordinatewise for some choices of supported fresh errors on both sides. -/
def overlap (k : ℕ) (e : LayoutAt r k) (z : HalfAt r k) (s : Bits (r k)) : Prop :=
  ∀ j, ∃ x ∈ support (fresh k), ∃ y ∈ support (fresh k),
    (Worst.internal k e s).2 j + x = aff (native k) (publicSamples k) z s j + y

theorem overlap_close {k : ℕ} {e : LayoutAt r k} {z : HalfAt r k} {s : Bits (r k)}
    (h : overlap k e z s) : closeOnPairs k e (middle k) (2 * wideRadius k) z s := by
  intro i j _
  let l := middle k
  obtain ⟨x,hx,y,hy,he⟩ := h (column k e i j l)
  rw [add_comm _ y] at he
  rw [sub_eq_sub_iff_add_eq_add.mpr he, two_mul]
  exact (centeredRepr_sub_natAbs_le _ _).trans
    (Nat.add_le_add (fresh_bound k y hy) (fresh_bound k x hx))

noncomputable def overlaps (k : ℕ) (e : LayoutAt r k) {m : ℕ} (z : Fin m → HalfAt r k) :=
  Finset.univ.filter fun s ↦ ∃ i, overlap k e (z i) s

theorem overlap_mass {P : Polynomial ℕ} {E : ∀ j, LayoutAt r j}
    {μ : ∀ j, ProbComp (Bits (r j))} (h : priorHardAt P E μ) (M : Polynomial ℕ)
    (z : ∀ j, Fin (M.eval j) → HalfAt r j) :
    negligible (fun j ↦ ENNReal.ofReal (mass (r := r) j (μ j) (overlaps j (E j) (z j)))) := by
  refine negligible_of_le ?_ (menu_mass h 2 M z)
  intro j
  apply ENNReal.ofReal_le_ofReal
  unfold mass
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ ENNReal.toReal_nonneg)
  intro s hs
  obtain ⟨i,hi⟩ := (Finset.mem_filter.mp hs).2
  rw [Polynomial.eval_ofNat]
  exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,overlap_close hi⟩⟩

end

/-! ## Weight of the product equations at the reduced modulus -/

section

open Padding
open Disclosure.Selective.Counts (radixSize radix_size)
variable (k : ℕ)
local notation "D" => radixSize k
local notation "T" => ZMod (radixSize k * radixSize k)
local notation "N" => dimension k
noncomputable def compatible (X : Padding.System k) (B : ℕ) :=
  Finset.univ.filter fun s ↦ Padding.consistent k s X B

theorem embed_product (hk : 1 ≤ k) (s : Bits N) (i j : Fin N) (h : i < j) :
    embedDigit k (productBit k s ⟨(i,j),h⟩) =
      (D:T) * (binaryEmbed s i * binaryEmbed s j) := by
  have hd : 1 < D := by rw [radix_size k hk]; exact one_lt_pow₀ (by decide) (by unfold scale; omega)
  have hu : embedDigit k 1 = (D:T) := by
    change (↑(D * (1:ZMod D).val) : T) = _
    rw [show (1:ZMod D).val = 1 by simpa using ZMod.val_natCast_of_lt hd]
    simp
  cases hi : s i <;> cases hj : s j <;> simp [productBit,binaryEmbed,hi,hj,hu]

theorem compatible_pairs (hk : 1 ≤ k) (X : Padding.System k) {B E : ℕ} (he : B ≤ E) :
    Pairs (compatible k X B) (D*D) D E := by
  intro i j hij
  let p : Edge k := ⟨(i,j),hij⟩
  let c := ((X p).2, fun l ↦ -(X p).1 l)
  refine ⟨_,⟨c,rfl⟩,?_⟩
  intro x
  have hh := (Finset.mem_filter.mp x.property).2 p
  have hc : form (compatible k X B) c x = (X p).2 - dotProduct (binaryEmbed x.val) (X p).1 := by
    simp only [form,c,coord,neg_mul,Finset.sum_neg_distrib,sub_eq_add_neg,dotProduct]
    congr 2
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [Padding.residual, embed_product k hk _ i j hij,← LatticeCrypto.centeredRepr_natAbs_neg] at hh
  rw [hc]
  simp only [coord]
  convert hh.trans he using 3
  abel

/-- Even the auxiliary system with a single product weight can be consistent
with only a near-linear number of secrets, uniformly over the equations. -/
theorem compatible_bound (t : ℕ) (ht : 0 < t) (F : Polynomial ℕ) :
    ∀ᶠ j in atTop, ∀ X : Padding.System j, ∀ B ≤ F.eval j * 2^j,
      t * (compatible j X B).card ≤ (t+1)*(dimension j+1) := by
  filter_upwards [window t ht F,eventually_ge_atTop 1] with j h hj
  intro X B hb
  refine h le_rfl (NeZero.pos _) ?_ ?_ (compatible_pairs j hj X hb)
  · apply Nat.mul_le_mul_right
    rw [radix_size j hj]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · rw [radix_size j hj,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold scale; omega)

end

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Approx
