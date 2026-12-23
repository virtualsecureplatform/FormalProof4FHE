import FormalProof4FHE.LWE.GSWOneCircularSwitchFiber
import FormalProof4FHE.LWE.GSWOneCircularSidon

/-! # List size for full-weight cross products -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Separate.Sum.Near.Margin.Menu.Inner.Rigidity
open GSWQuadraticPreimageGSW GSWGadget Restriction GSWSelfKey GSWSampling Prediction Extrapolate Recycle TFHE.NoiseBounds

open LatticeCrypto
variable {q d m g a B : ℕ} [NeZero q] (e : Fin m ⊕ Fin g ≃ Fin d)
local notation "Tri" => BatchTranscript (ZMod q) d (d.choose 2)

omit [NeZero q] in
theorem linear {x y z w : Bits d} (h : Sidon.code x y = Sidon.code z w)
    (Z : Tri) (c : Triangle.Index d) :
    inputPhase Z x c - inputPhase Z y c = inputPhase Z z c - inputPhase Z w c := by
  have ht := Sidon.affine h (q := q) (fun i ↦ -Z.1 i c,Z.2 c)
  simpa [Product.value,inputPhase,vecMul,dotProduct,sub_eq_add_neg] using ht

def Good (a B : ℕ) (Z : Tri) (x : Bits d) :=
  ∀ (i : Fin m) (j : Fin g),
    let c := Triangle.slot (e (.inl i)) (e (.inr j)) (by simp)
    (centeredRepr (Triangle.signal a x c - inputPhase Z x c)).natAbs ≤ B

theorem collision (hq : 2 * 2^a ≤ q) (hb : 4*B < 2^a) {Z : Tri}
    {x y z w : Bits d} (hx : Good e a B Z x) (hy : Good e a B Z y)
    (hz : Good e a B Z z) (hw : Good e a B Z w)
    (hc : Sidon.code x y = Sidon.code z w)
    (i : Fin m) (j : Fin g)
    (hi : x (e (.inl i)) ≠ z (e (.inl i)))
    (hj : x (e (.inr j)) ≠ y (e (.inr j))) : False := by
  let I := e (.inl i)
  let J := e (.inr j)
  have hij : I ≠ J := by simp [I,J]
  let c := Triangle.slot I J hij
  let R := fun t ↦ Triangle.signal a t c - inputPhase Z t c
  have h1 : (centeredRepr (R x - R y)).natAbs ≤ B+B :=
    (centeredRepr_sub_natAbs_le _ _).trans (Nat.add_le_add (hx i j) (hy i j))
  have h2 : (centeredRepr (R z - R w)).natAbs ≤ B+B :=
    (centeredRepr_sub_natAbs_le _ _).trans (Nat.add_le_add (hz i j) (hw i j))
  have h3 := (centeredRepr_sub_natAbs_le _ _).trans (Nat.add_le_add h1 h2)
  have he : R x - R y - (R z - R w) = Triangle.signal a x c - Triangle.signal a y c -
      (Triangle.signal a z c - Triangle.signal a w c) := by
    unfold R
    linear_combination -linear hc Z c
  have hI : x I = y I ∧ z I = w I := by
    have aux : ∀ p q r t : Bool, p ≠ r → Sidon.digit p q = Sidon.digit r t →
        p = q ∧ r = t := by decide
    exact aux _ _ _ _ hi (congrFun hc I)
  have hJ : x J = z J ∧ y J = w J := by
    have aux : ∀ p q r t : Bool, p ≠ q → Sidon.digit p q = Sidon.digit r t →
        p = r ∧ q = t := by decide
    exact aux _ _ _ _ hj (congrFun hc J)
  have hm : (centeredRepr ((2:ZMod q)^a)).natAbs = 2^a := by
    have hp : 0 < (2:ℕ)^a := by positivity
    have hv : ((2:ZMod q)^a).val = 2^a := by
      rw [← Nat.cast_ofNat (R := ZMod q) (n := 2),← Nat.cast_pow,ZMod.val_natCast,
        Nat.mod_eq_of_lt (show 2^a < q by omega)]
    rw [centeredRepr_of_le (by rw [hv]; omega),hv,Int.natAbs_natCast]
  change x I ≠ z I at hi
  change x J ≠ y J at hj
  rw [he] at h3
  simp only [c,Triangle.signal_slot,binaryEmbed,← hI.1,← hI.2,← hJ.1,← hJ.2] at h3
  cases hi' : x I <;> cases hz' : z I <;> simp [hi',hz'] at hi
  all_goals
    cases hj' : x J <;> cases hy' : y J <;> simp [hj',hy'] at hj
    all_goals simp [hi',hz',hj',hy',centeredRepr_natAbs_neg,hm] at h3; omega

theorem separated (hq : 2 * 2^a ≤ q) (hb : 4*B < 2^a) {Z : Tri}
    {b c : Bits g} (hne : b ≠ c) (S T : Finset (Bits m))
    (hs : ∀ x ∈ S, Good e a B Z (join e Bool (x,b)))
    (ht : ∀ y ∈ T, Good e a B Z (join e Bool (y,c))) :
    S.card * T.card ≤ 3^m := by
  let f := fun p : ↥S × ↥T ↦ Sidon.code p.1.val p.2.val
  have hf : Function.Injective f := by
    rintro ⟨⟨x,hx⟩,⟨y,hy⟩⟩ ⟨⟨z,hz⟩,⟨w,hw⟩⟩ he
    change Sidon.code x y = Sidon.code z w at he
    have hc : Sidon.code (join e Bool (x,b)) (join e Bool (y,c)) =
        Sidon.code (join e Bool (z,b)) (join e Bool (w,c)) := by
      funext i
      obtain ⟨v,rfl⟩ := e.surjective i
      cases v with
      | inl i => simpa [Sidon.code,join] using congrFun he i
      | inr j => simp [Sidon.code,join]
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hne
    have hxz : x = z := by
      funext i
      by_contra hi
      exact collision e hq hb (hs x hx) (ht y hy) (hs z hz) (ht w hw) hc i j
        (by simpa [join] using hi) (by simpa [join] using hj)
    have hyw : y = w := by
      funext i
      have hu : ∀ p q r : Bool, Sidon.digit p q = Sidon.digit p r → q = r := by decide
      subst z
      exact hu _ _ _ (congrFun he i)
    exact Prod.ext (Subtype.ext hxz) (Subtype.ext hyw)
  simpa [Fintype.card_prod,Fintype.card_fun] using Fintype.card_le_of_injective f hf

theorem slice_size {l t : ℕ} (hq : 2 * 2^a ≤ q) (hb : 4*B < 2^a)
    (v : Bits t ↪ Bits g) (Z : Fin l → Tri)
    (cover : ∀ b x, ∃ j, Good e a B (Z j) (join e Bool (x,v b)))
    (hroom : l^2 * 3^m < 4^m) : 2^t ≤ l := by
  classical
  let S := fun (b : Bits t) (i : Fin l) ↦
    Finset.univ.filter fun x : Bits m ↦ Good e a B (Z i) (join e Bool (x,v b))
  have many (b : Bits t) : ∃ i, 2^m ≤ l * (S b i).card := by
    have hu : Finset.univ ⊆ Finset.univ.biUnion (S b) := by
      intro x _
      obtain ⟨i,hi⟩ := cover b x
      exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
    have hh := (Finset.card_le_card hu).trans Finset.card_biUnion_le
    simp only [Finset.card_univ,Bits,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool] at hh
    obtain ⟨j,_⟩ := cover b (fun _ ↦ false)
    obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun i ↦ (S b i).card)
      ⟨j,Finset.mem_univ _⟩
    refine ⟨i,hh.trans ?_⟩
    simpa using Finset.sum_le_sum hi
  choose pick hp using many
  have hin : Function.Injective pick := by
    intro b c h
    by_contra hn
    have hb' := hp b
    rw [h] at hb'
    have hu := separated e hq hb (Z := Z (pick c)) (v.injective.ne hn) (S b (pick c)) (S c (pick c))
      (fun _ hx ↦ (Finset.mem_filter.mp hx).2) (fun _ hx ↦ (Finset.mem_filter.mp hx).2)
    have ht := Nat.mul_le_mul hb' (hp c)
    rw [mul_mul_mul_comm,← sq l,← mul_pow,show 2*2 = (4:ℕ) by decide] at ht
    exact hroom.not_ge (ht.trans (Nat.mul_le_mul_left _ hu))
  simpa [Bits,Fintype.card_fun] using Fintype.card_le_of_injective pick hin

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

theorem room {l : ℕ} (hl : l < 2^g) (hm : 5*g ≤ m) :
    l^2 * 3^m < 4^m := by
  calc
    _ < (2^g)^2 * 3^m := by gcongr
    _ = (4 * 3^5)^g * 3^(m-5*g) := by
      rw [mul_pow,← pow_mul 3, mul_assoc,← pow_add,Nat.add_sub_of_le hm,← pow_mul,
        Nat.mul_comm g 2,pow_mul]
      norm_num
    _ ≤ (4^5)^g * 4^(m-5*g) := by gcongr <;> decide
    _ = _ := by rw [← pow_mul,← pow_add,Nat.add_sub_of_le hm]

theorem slice_necessary {k h l t : ℕ} (hk : 7 ≤ k)
    (u : Fin m ⊕ Fin g ≃ Fin (cubic k)) (S : Finset (Fin (cubic k)))
    (hs : ∀ j, u (.inr j) ∈ S)
    (v : Bits t ↪ Bits g) (Z : Fin l → Source k) (pick : Bits (cubic k) → Fin l)
    (hf : ∀ b x, let s := join u Bool (x,v b)
                  ∀ c, (centeredRepr (mixed k h S s c - inputPhase (Z (pick s)) s c)).natAbs ≤ 2^exponent k h)
    (hl : l^2 * 3^m < 4^m) : 2^t ≤ l := by
  have ht : 8 ≤ scale k := by unfold scale; omega
  have hn : 4 * scale k ≤ scale k ^ 2 := by nlinarith
  have hq : 2 * 2^cutoff k ≤ modulus k := by
    unfold modulus
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by unfold cutoff; omega)
  have hb : 4 * 2^exponent k h < 2^cutoff k := by
    rw [show 4 = (2:ℕ)^2 by decide,← pow_add]
    exact Nat.pow_lt_pow_right (by decide) (by unfold cutoff exponent; omega)
  refine slice_size u hq hb v Z ?_ hl
  intro b x₀
  let s := join u Bool (x₀,v b)
  refine ⟨pick s,?_⟩
  intro i j
  let x := u (.inl i)
  let y := u (.inr j)
  have hxy : x ≠ y := by simp [x,y]
  let c := Triangle.slot x y hxy
  have hc : touches S c := by
    refine ⟨min x y,max x y,?_,rfl,?_⟩
    · rcases lt_or_gt_of_ne hxy with h'|h'
      · simpa [min_eq_left h'.le,max_eq_right h'.le] using h'
      · simpa [min_eq_right h'.le,max_eq_left h'.le] using h'
    rcases le_total x y with h'|h'
    · exact Or.inr ((max_eq_right h').symm ▸ (show y ∈ S from hs j))
    exact Or.inl ((min_eq_right h').symm ▸ (show y ∈ S from hs j))
  have hz := hf b x₀ c
  change (centeredRepr (mixed k h S s c - inputPhase (Z (pick s)) s c)).natAbs ≤ _ at hz
  rw [mixed,ite_eq_left hc,genuineSignal] at hz
  exact hz

theorem exact_size {k h l : ℕ} (hk : 7 ≤ k)
    (u : Fin m ⊕ Fin g ≃ Fin (cubic k)) (S : Finset (Fin (cubic k)))
    (hs : ∀ j, u (.inr j) ∈ S) (hc : S.card = g) (hm : 5*g ≤ m) :
    (∃ (Z : Fin l → Source k) (pick : Bits (cubic k) → Fin l),
      Fits k h (mixed k h S) (fun s ↦ Z (pick s))) ↔ 2^g ≤ l := by
  constructor
  · rintro ⟨Z,pick,hf⟩
    by_contra! he
    exact he.not_ge (slice_necessary hk u S hs (Function.Embedding.refl _) Z pick
      (fun _ _ ↦ hf.2 _) (room he hm))
  intro hl
  exact fit k h l S hk (by rwa [hc])

theorem slice_min {k h l t : ℕ} (hk : 7 ≤ k)
    (u : Fin m ⊕ Fin g ≃ Fin (cubic k)) (S : Finset (Fin (cubic k)))
    (hs : ∀ j, u (.inr j) ∈ S)
    (v : Bits t ↪ Bits g) (Z : Fin l → Source k) (pick : Bits (cubic k) → Fin l)
    (hf : ∀ b x, let s := join u Bool (x,v b)
                  ∀ c, (centeredRepr (mixed k h S s c - inputPhase (Z (pick s)) s c)).natAbs ≤ 2^exponent k h)
    (hm : 5*t ≤ m) : 2^t ≤ l := by
  by_contra! he
  exact he.not_ge (slice_necessary hk u S hs v Z pick hf (room he hm))

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Separate.Sum.Near.Margin.Menu.Inner.Rigidity
