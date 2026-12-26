import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstAffineSupport

/-! # Counting the mass of bit restrictions

The total weight and the weighted bit sums determine the evaluation of
every affine form against a choice of weights. Equality of weighted sums
can be tested at a single scale if the totals cannot wrap modulo q. -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Approx
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open TFHE.NoiseBounds

section

variable {n q : ℕ} [NeZero q] {S : Finset (Bits n)} {B E : ℕ}
local notation "R" => ZMod q
local notation "mag" => LatticeCrypto.centeredRepr
/-- An affine function with uniform, centered error at most `E` on `S`. -/
def Fits (S : Finset (Bits n)) (E : ℕ) (f : ↥S → R) :=
  ∃ g, represent S g ∧ ∀ x, (mag (f x - g x)).natAbs ≤ E

theorem of_represent {f : ↥S → R} (h : represent S f) : Fits S E f := by
  refine ⟨f,h,?_⟩
  intro x
  simpa only [sub_self,Nat.cast_zero] using
    (centeredRepr_natCast_natAbs_le (q := q) 0).trans (Nat.zero_le E)

theorem Fits.add {f g : ↥S → R} (hf : Fits S E f) (hg : Fits S B g) :
    Fits S (E+B) (fun x ↦ f x + g x) := by
  obtain ⟨a,ha,hfa⟩ := hf
  obtain ⟨b,hb,hgb⟩ := hg
  refine ⟨_,add_form S ha hb,fun x ↦ ?_⟩
  rw [add_sub_add_comm]
  exact (centeredRepr_add_natAbs_le _ _).trans (Nat.add_le_add (hfa x) (hgb x))

omit [NeZero q] in
theorem Fits.neg {f : ↥S → R} (hf : Fits S E f) :
    Fits S E (fun x ↦ -f x) := by
  obtain ⟨a,ha,hfa⟩ := hf
  refine ⟨_,scale_form S (-1) ha,fun x ↦ ?_⟩
  rw [neg_one_mul, neg_sub_neg]
  simpa only [neg_sub, LatticeCrypto.centeredRepr_natAbs_neg] using
    (LatticeCrypto.centeredRepr_natAbs_neg (f x - a x)).le.trans (hfa x)

variable {a b D : ℕ}

def entry (x : Bits n) : Option (Fin n) → ℕ
  | none => 1
  | some i => if x i then 1 else 0

/-- The first entry counts total weight, the others count weighted ones. -/
def counts (hD : S.card * b < D) (c : ↥S → Fin b) (i : Option (Fin n)) : Fin D :=
  ⟨∑ x : ↥S, (c x).val * entry x.val i, by
    refine lt_of_le_of_lt ?_ hD
    have hu (x : ↥S) : (c x).val * entry x.val i ≤ b := by
      have he : entry x.val i ≤ 1 := by
        cases i <;> simp [entry]
        split <;> decide
      exact (Nat.mul_le_mul (c x).isLt.le he).trans_eq (Nat.mul_one _)
    simpa using Finset.sum_le_sum (fun x (_ : x ∈ Finset.univ) ↦ hu x)⟩

omit [NeZero q] in
theorem weighted_sum (hD : S.card * b < D) (c : ↥S → Fin b)
    (a : R × (Fin n → R)) :
    (∑ x : ↥S, ((c x).val:R) * form S a x) =
      ∑ i, (Option.elim i a.1 a.2) * ((counts hD c i).val:R) := by
  have ht (x : ↥S) : form S a x =
      ∑ i, (Option.elim i a.1 a.2) * ((entry x.val i):R) := by
    rw [Fintype.sum_option]
    simp [form,entry,coord,binaryEmbed,Option.elim]
  simp_rw [ht, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [counts,Nat.cast_sum,Nat.cast_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ ↦ mul_left_comm _ _ _

theorem separation (h : b*a ≤ q) {i j : Fin b} (hi : j.val < i.val) :
    a ≤ (mag (((i.val:R) * (a:R)) - ((j.val:R) * (a:R)))).natAbs := by
  have hl : a ≤ (i.val - j.val) * a := by
    simpa using Nat.mul_le_mul_right a (show 1 ≤ i.val - j.val by omega)
  have hu : (i.val - j.val) * a + a ≤ q := by
    rw [← Nat.succ_mul]
    exact (Nat.mul_le_mul_right a (by omega)).trans h
  by_cases ha : a = 0
  · subst a; exact Nat.zero_le _
  rw [← sub_mul,← Nat.cast_sub hi.le,← Nat.cast_mul,
    LatticeCrypto.centeredRepr_eq_valMinAbs,ZMod.valMinAbs_def_pos,
    ZMod.val_natCast_of_lt (by omega)]
  split <;> omega

end

/-! ## Restriction to one bit at a single gadget weight -/

section

variable {n q : ℕ} [NeZero q] {S : Finset (Bits n)} {a b B D : ℕ}
local notation "R" => ZMod q
local notation "mag" => LatticeCrypto.centeredRepr
/-- One common scale suffices, with a separate affine form for each unordered pair. -/
def Pairs (S : Finset (Bits n)) (q a B : ℕ) : Prop :=
  ∀ i j : Fin n, i < j → Fits S B
    (fun x ↦ (a:ZMod q) * (coord S i x * coord S j x))

omit [NeZero q] in
theorem Pairs.subset (h : Pairs S q a B) {T : Finset (Bits n)} (hT : T ⊆ S) :
    Pairs T q a B := by
  intro i j hij
  obtain ⟨_,⟨c,rfl⟩,hc⟩ := h i j hij
  exact ⟨_,⟨c,rfl⟩,fun x ↦ hc ⟨x.val,hT x.property⟩⟩

theorem with_diagonal (h : Pairs S q a B) (i j : Fin n) :
    Fits S B (fun x ↦ (a:R) * (coord S i x * coord S j x)) := by
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact h i j hlt
  · have he (x : ↥S) : (coord S i x : R) * coord S i x = coord S i x := by
      cases hb : x.val i <;> simp [coord,binaryEmbed,hb]
    simp_rw [he]
    exact of_represent (scale_form S _ (proj_form S i))
  · convert h j i hgt using 1
    funext x
    rw [mul_comm (coord S i x)]

omit [NeZero q] in
theorem entry_form (j : Option (Fin n)) :
    represent S (fun x ↦ (entry x.val j:R)) := by
  cases j with
  | none => simpa [entry] using const_form S (1:R)
  | some j =>
    convert proj_form (q := q) S j using 1
    funext x
    simp [entry,coord,binaryEmbed]

theorem selected (h : Pairs S q a B) (i : Fin n) (v : Bool) (j : Option (Fin n)) :
    Fits S B (fun x ↦ if x.val i = v then (a:R) * (entry x.val j:R) else 0) := by
  have hp : Fits S B (fun x ↦ if x.val i = true then (a:R) * (entry x.val j:R) else 0) := by
    cases j with
    | none =>
      simpa [coord,entry,binaryEmbed,mul_ite] using
        of_represent (E := B) (scale_form S (a:R) (proj_form S i))
    | some j =>
      convert with_diagonal h i j using 1
      funext x
      cases hi : x.val i <;> simp [entry,coord,binaryEmbed,hi]
  cases v
  · have hn := (of_represent (E := 0) (scale_form S (a:R) (entry_form j))).add hp.neg
    rw [zero_add] at hn
    convert hn using 1
    funext x
    cases x.val i <;> simp
  · exact hp

/-- Retain the weight at a point precisely when its ith bit equals v. -/
def keep (c : ↥S → Fin b) (i : Fin n) (v : Bool) (x : ↥S) : Fin b :=
  if x.val i = v then c x else ⟨0,(Nat.zero_le _).trans_lt (c x).isLt⟩

theorem weight_error (c : ↥S → Fin b) (f g : ↥S → R)
    (hf : ∀ x, (mag (f x - g x)).natAbs ≤ B) :
    (mag ((∑ x, ((c x).val:R) * f x) - ∑ x, ((c x).val:R) * g x)).natAbs ≤
      S.card * (b * B) := by
  rw [← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  have hu (x : ↥S) : (mag (((c x).val:R) * (f x - g x))).natAbs ≤ b * B :=
    (centeredRepr_mul_natAbs_le _ _).trans (Nat.mul_le_mul
      ((centeredRepr_natCast_natAbs_le _).trans (c x).isLt.le) (hf x))
  refine (centeredRepr_finset_sum_natAbs_le _ Finset.univ).trans ?_
  simpa using Finset.sum_le_sum (fun x (_ : x ∈ Finset.univ) ↦ hu x)

omit [NeZero q] in
theorem selected_sum (hD : S.card * b < D) (c : ↥S → Fin b)
    (i : Fin n) (v : Bool) (j : Option (Fin n)) (z : R) :
    (∑ x, ((c x).val:R) * (if x.val i = v then z * (entry x.val j:R) else 0)) =
      ((counts hD (keep c i v) j).val:R) * z := by
  simp only [counts,Nat.cast_sum,Nat.cast_mul,Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  unfold keep
  split <;> simp [mul_comm,mul_left_comm]

theorem keep_counts (h : Pairs S q a B) (hD : S.card * b < D)
    (ha : D*a ≤ q) (he : 2 * (S.card * (b*B)) < a)
    {c d : ↥S → Fin b} (hc : counts hD c = counts hD d) (i : Fin n) (v : Bool) :
    counts hD (keep c i v) = counts hD (keep d i v) := by
  funext j
  obtain ⟨_,⟨p,rfl⟩,hp⟩ := selected h i v j
  have hl (u t : ↥S → Fin b) (hut : counts hD u = counts hD t) :
      (counts hD (keep u i v) j).val ≤ (counts hD (keep t i v) j).val := by
    have hu := weight_error u _ _ hp
    have ht := weight_error t _ _ hp
    rw [weighted_sum hD,hut,selected_sum hD] at hu
    rw [weighted_sum hD,selected_sum hD] at ht
    have hm := (centeredRepr_sub_natAbs_le _ _).trans (Nat.add_le_add hu ht)
    rw [sub_sub_sub_cancel_right,← two_mul] at hm
    exact le_of_not_gt fun hlt ↦ (not_lt_of_ge (separation ha hlt)) (hm.trans_lt he)
  exact Fin.ext (le_antisymm (hl c d hc) (hl d c hc.symm))

theorem level_injective (h : Pairs S q a B) (hD : S.card * b < D)
    (ha : D*a ≤ q) (he : 2 * (S.card * (b*B)) < a) :
    Function.Injective (counts hD) := by
  intro c d hc
  funext y
  let cut (t : Finset (Fin n)) (f : ↥S → Fin b) (x : ↥S) : Fin b :=
    if ∀ i ∈ t, x.val i = y.val i then f x else ⟨0,(Nat.zero_le _).trans_lt (f x).isLt⟩
  have ht (t : Finset (Fin n)) : counts hD (cut t c) = counts hD (cut t d) := by
    induction t using Finset.induction_on with
    | empty => simpa [cut] using hc
    | @insert i t _ ih =>
      have hu (f : ↥S → Fin b) : cut (insert i t) f = keep (cut t f) i (y.val i) := by
        funext x
        simp only [cut,keep,Finset.forall_mem_insert]
        split_ifs <;> first | rfl | tauto
      rw [hu,hu]
      exact keep_counts h hD ha he ih _ _
  have hv (f : ↥S → Fin b) : (counts hD (cut Finset.univ f) none).val = (f y).val := by
    simp only [counts,entry,mul_one]
    rw [Fintype.sum_eq_single y]
    · simp [cut]
    · intro x hx
      have hn : ¬∀ i ∈ (Finset.univ : Finset (Fin n)), x.val i = y.val i :=
        fun hxy ↦ hx (Subtype.ext (funext fun i ↦ hxy i (Finset.mem_univ _)))
      simp only [cut,hn,ite_false]
  exact Fin.ext ((hv c).symm.trans ((congrArg (fun u ↦ (u none).val) (ht Finset.univ)).trans
    (hv d)))

/-- A common scale is enough if small totals do not wrap and accumulated
approximation errors are smaller than the distance between grid points. -/
theorem single_level (h : Pairs S q a B)
    {P t : ℕ} (ht : 0 < t) (hp : 2*(n+1)+1 < P)
    (ha : P^(t+1)*a ≤ q) (he : 2 * (P * (P^t*B)) ≤ a) (hb : 0 < a) :
    t * S.card ≤ (t+1) * (n+1) := by
  obtain ⟨T,hT,hc⟩ := Finset.exists_subset_card_eq
    (min_le_left S.card (2*(n+1)+1))
  have htp : T.card < P := hc.le.trans_lt ((min_le_right _ _).trans_lt hp)
  have hp' : 1 < P := by omega
  have hd : T.card * P^t < P^(t+1) := by
    rw [pow_succ,mul_comm]
    exact Nat.mul_lt_mul_of_pos_left htp (by positivity)
  have he' : 2 * (T.card * (P^t*B)) < a := by
    by_cases hz : B = 0
    · simpa [hz] using hb
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left
      (Nat.mul_lt_mul_of_pos_right htp (by positivity)) (by decide)) he
  have hi := level_injective (h.subset hT) hd ha he'
  have hc' := Fintype.card_le_of_injective _ hi
  simp only [Fintype.card_fun,Fintype.card_coe,Fintype.card_option,Fintype.card_fin,
    ← pow_mul,Nat.pow_le_pow_iff_right hp',hc] at hc'
  by_cases hsmall : S.card ≤ 2*(n+1)+1
  · rwa [min_eq_left hsmall] at hc'
  rw [min_eq_right (le_of_not_ge hsmall)] at hc'
  have hu : (t+1)*(n+1) ≤ t*(2*(n+1)) := by
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  rw [mul_add,mul_one] at hc'
  omega

end

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Approx
