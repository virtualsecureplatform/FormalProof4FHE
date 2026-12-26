import FormalProof4FHE.LWE.GSWOneCircularDisplacedRankReader

/-! # Circuit size and separation from counting distinct translations -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.DisplacedRank

open GSWSelfKey Prediction GSWSampling Security GSWStoredSecurityView
open RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit (Hard Small Mixture)
open StoredParity.Circuit
open Tangent.Clique.Direct.Reorder.Block (cubic)
/-! ## Efficient selection by the first marked row -/

variable (k : ℕ)
local notation "N" => dimension k
local notation "Body" => Correction.Affine.Body k
local notation "Pos" => Fin (dimension k)
local notation "Cells" => Finset (Fin (dimension k))

open DisplacedBlocks (Patterns)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow)
open IntervalCover.Circuit.Gates.Decode (unpack)
local notation "Z" => ZMod (modulus k)
local notation "pub" => publicSamples k
local notation "Col" => Fin (count k)
local notation "tag" => publicColumn (native k) (n := N) (p := pub)
local notation "raw" => unpack (native k) (publicSamples k) (n := N)
local notation "Head" => Fin (dimension k) → ZMod (modulus k)

open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
  (Builds combine bit width word)
open IntervalCover.Circuit.Gates.Validation (every)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
local notation "V" => StoredParity.Circuit.View k
local notation "Src" => StoredParity.Circuit.wires k

def low (z : Z) := z.val.testBit 0

theorem low_one : low k 1 = true := by
  have hm : 1 < modulus k := by
    unfold modulus scale
    exact one_lt_pow₀ (by decide) (by positivity)
  let _ : Fact (1 < modulus k) := ⟨hm⟩
  simp [low,ZMod.val_one]

def valid (i : Pos) (a : Bool) := a || decide (i.val + 1 = N)

def marked (z : Head) : Cells := Finset.univ.filter fun i ↦ valid k i (low k (z i))

theorem marked_ne (z : Head) : (marked k z).Nonempty := by
  have hn := dimension_ge k
  refine ⟨⟨N-1,by omega⟩,?_⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  simp only [valid,Nat.sub_add_cancel (show 1 ≤ N by omega),decide_true,Bool.or_true]

/-- Return the first row with low bit one, defaulting to the final row. -/
def address (z : Head) : Pos := (marked k z).min' (marked_ne k z)

theorem address_onto : Function.Surjective (address k) := by
  intro i
  let z : Head := fun j ↦ if j = i then 1 else 0
  refine ⟨z,le_antisymm (Finset.min'_le _ i ?_) ?_⟩
  · simp [marked,valid,z,low_one]
  have h := Finset.min'_mem (marked k z) (marked_ne k z)
  change address k z ∈ marked k z at h
  by_cases he : address k z = i
  · exact he.ge
  have hx : low k 0 = false := by simp [low]
  have hh : valid k (address k z) (low k (z (address k z))) = true :=
    (Finset.mem_filter.mp h).2
  rw [valid,show z (address k z) = 0 from ite_eq_right he,hx,Bool.false_or] at hh
  have hv := of_decide_eq_true hh
  omega

def guard (i j : Pos) (a : Bool) :=
  decide ((i = j → valid k i a = true) ∧ (valid k i a = true → j ≤ i))

theorem address_iff (z : Head) (j : Pos) :
    address k z = j ↔ ∀ i, guard k i j (low k (z i)) = true := by
  simp only [guard,decide_eq_true_eq]
  constructor
  · rintro rfl i
    constructor
    · rintro rfl
      exact (Finset.mem_filter.mp (Finset.min'_mem _ (marked_ne k z))).2
    intro h
    exact Finset.min'_le (marked k z) i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  intro h
  exact le_antisymm (Finset.min'_le (marked k z) j (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,(h j).1 rfl⟩)) ((h _).2 (Finset.mem_filter.mp
      (Finset.min'_mem _ (marked_ne k z))).2)

def addr (c : Fin pub) (X : V) := address k (column k c (raw X).1)

theorem read_mask (j : Pos) (a : Col) :
    Builds Src {fun X ↦ low k ((raw X).1 j a)} 0 := by
  have hw : 0 < width k := by unfold width scale; positivity
  apply Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.single
  refine ⟨bit (q := modulus k) (n := N) (m := count k) (w := width k)
    (some j,a,⟨0,hw⟩),⟨_,rfl⟩,?_⟩
  funext X
  simp only [Function.comp_apply,bit,word,BitVec.getLsbD_ofNat,decide_eq_true hw,Bool.true_and]
  rfl

theorem read_body (a : Col) :
    Builds Src {fun X ↦ low k ((raw X).2 a)} 0 := by
  have hw : 0 < width k := by unfold width scale; positivity
  apply Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.single
  refine ⟨bit (q := modulus k) (n := N) (m := count k) (w := width k)
    (none,a,⟨0,hw⟩),⟨_,rfl⟩,?_⟩
  funext X
  simp only [Function.comp_apply,bit,word,BitVec.getLsbD_ofNat,decide_eq_true hw,Bool.true_and]
  rfl

theorem addr_build (c : Fin pub) (j : Pos) :
    Builds Src {fun X ↦ decide (addr k c X = j)} (N * (1+1)) := by
  let P (i : Pos) (X : V) := guard k i j (low k ((raw X).1 i (tag c))) = true
  have h (i : Pos) : Builds Src {fun X ↦ decide (P i X)} 1 := by
    simpa only [P,decide_eq_true_eq] using!
      combine (read_mask k i (tag c)) (Builds.constant _ false) (fun a _ ↦ guard k i j a)
  have he : (fun X ↦ decide (addr k c X = j)) =
      fun X ↦ @decide (∀ i, P i X) Fintype.decidableForallFintype := by
    funext X
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact address_iff k _ _
  rw [he]
  simpa only [Fintype.card_fin] using! every P h

/-! ## Circuit size for reading a selected mask bit jointly with a body test -/

theorem mux (c : Fin pub) {a : ℕ} (f : Pos → V → Bool)
    (h : ∀ i, Builds Src {f i} a) :
    Builds Src {fun X ↦ f (addr k c X) X} (N * (N * (1+1) + a + 1 + 1)) := by
  let P (i : Pos) (X : V) := addr k c X = i → f i X = true
  have ht (i) : Builds Src {fun X ↦ decide (P i X)} (N * (1+1) + a + 1) := by
    have he : (fun X ↦ decide (P i X)) = fun X ↦ !decide (addr k c X = i) || f i X := by
      funext X
      apply Bool.eq_iff_iff.mpr
      simp [P,imp_iff_not_or]
    rw [he]
    exact combine (addr_build k c i) (h i) fun x y ↦ !x || y
  have he : (fun X ↦ f (addr k c X) X) =
      fun X ↦ @decide (∀ i, P i X) Fintype.decidableForallFintype := by
    funext X
    apply Bool.eq_iff_iff.mpr
    simp [P]
  rw [he]
  simpa only [Fintype.card_fin] using! every P ht

def checkBit (H : Body → Bool) (b : Body) (a : Z) := low k a ^^ H b

theorem separates (H : Body → Bool) (b : Body) : checkBit k H b 0 ≠ checkBit k H b 1 := by
  have hz : low k 0 = false := by simp [low]
  simp only [checkBit,low_one,hz]
  cases H b <;> decide

def reader (c d : Fin pub) (H : Body → Bool) : ViewObserver k :=
  inspectPair k c d (address k) (checkBit k H)

noncomputable def gateBound (B : Polynomial ℕ) : Polynomial ℕ :=
  size * (size * (1+1) + size * (size * (1+1) + 0 + 1 + 1) + 1 + 1) + B + 1

theorem reader_size (c d : Fin pub) (B : Polynomial ℕ) (H : Body → Bool)
    (h : Builds Src {fun X ↦ H (raw X).2} (B.eval k)) :
    Mixture Src (reader k c d H) ((gateBound B).eval k) := by
  let f := fun j i (X : V) ↦ low k (slot k (raw X).1 j i)
  have hf (j i) : Builds Src {f j i} 0 := read_mask k i
    (levelRow k (j,i.succ) ⟨0,by change 0 < (k+1)^2; positivity⟩)
  have hg := mux k c (fun j X ↦ f j (addr k d X) X) (fun j ↦ mux k d (f j) (hf j))
  let out := fun X ↦ f (addr k c X) (addr k d X) X ^^ H (raw X).2
  have ho : Builds Src {out} ((gateBound B).eval k) := by
    simp only [gateBound,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_zero,
      Polynomial.eval_one,size_eq]
    exact combine hg h (· ^^ ·)
  exact ⟨Unit,inferInstance,fun _ ↦ 1,fun _ ↦ out,by simp,by simp,fun _ ↦ ho,
    fun X ↦ by simp only [Fintype.sum_unique,one_mul]; rfl⟩

theorem reader_rank (c d : Fin pub) (H : Body → Bool) (b : Body) (T : Cells) :
    (table k T (reader k c d H) b).rank ≤ 2 * N :=
  pair_rank k T c d _ _ b

theorem reader_count {m : ℕ} {c d : Fin pub} (cd : c ≠ d) (H : Body → Bool) (b : Body)
    (T : Cells) (ht : 1 < T.card) (h : Patterns k m (reader k c d H) b T) : 2^T.card ≤ m :=
  pair_count k T ht cd _ (address_onto k) _ b (separates k H b) h

/-! ## An efficient observer outside every polynomial bound on the number of translates -/

open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot square_bound)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled eventually_small)

/-- An everywhere bound on rank suffices without finding the block efficiently. -/
theorem admits_of_rank (d : ℕ → ℕ) (hd : ∀ i, d i ≤ dimension i) (J : Polynomial ℕ)
    (f : ∀ i, ViewObserver i)
    (h : ∀ i b T, (table i T (f i) b).rank ≤ J.eval i) :
    Admits (fun i ↦ d (atRoot i)) f := by
  refine ⟨J,negligible_of_eventuallyLE ?_ negligible_zero⟩
  filter_upwards [NativeScale.first_card d hd] with i hi
  have ht (b) : Fits i (d (atRoot i)) (J.eval i) (f i) b :=
    ⟨NativeScale.first i d,by rw [hi]; omega,h _ _ _⟩
  simp [rare,bad,ht]

theorem reader_secure (d : ℕ → ℕ) (hd : ∀ i, d i ≤ dimension i) (hl : Hard d)
    (c e : ∀ i, Fin (publicSamples i)) (B : Polynomial ℕ) (H : ∀ i, Correction.Affine.Body i → Bool)
    (h : ∀ i, Builds (StoredParity.Circuit.wires i)
      {fun X ↦ H i (unpack (native i) (publicSamples i) X).2} (B.eval i)) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i) (publicSamples i)
      (fresh i) (reader i (c i) (e i) (H i)))) := by
  refine secure (DisplacedBlocks.native_price d hd hl) (gateBound B)
    (fun i ↦ reader i (c i) (e i) (H i)) (fun i ↦ reader_size i _ _ B _ (h i))
    (admits_of_rank d hd (2*size) _ ?_)
  intro i b T
  rw [Polynomial.eval_mul,Polynomial.eval_ofNat,size_eq]
  exact reader_rank i _ _ _ b T

theorem reader_no_patterns (c e : ∀ i, Fin (publicSamples i)) (hne : ∀ i, c i ≠ e i)
    (H : ∀ i, Correction.Affine.Body i → Bool) (J : Polynomial ℕ) :
    ∀ᶠ i in atTop, ∀ b T, cubic (atRoot i) ≤ T.card →
      ¬Patterns i (J.eval i) (reader i (c i) (e i) (H i)) b T := by
  filter_upwards [eventually_small (scaled J DiscreteGaussianTail.half_pow_negligible)]
    with i hi
  have hj : J.eval i < 2^i := by
    rw [one_div,inv_pow,← div_eq_mul_inv,div_lt_one (by positivity)] at hi
    exact_mod_cast hi
  intro b T ht hp
  have hc : 4*(i+1) ≤ cubic (atRoot i) := by
    exact (square_bound i).trans ((Nat.pow_le_pow_left (Nat.le_succ _) 2).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) (by decide : 2 ≤ 3)))
  exact hj.not_ge ((Nat.pow_le_pow_right (by decide : 0 < 2) (show i ≤ T.card by omega)).trans
    (reader_count i (hne i) (H i) b T (by omega) hp))

theorem public_two : 2 ≤ pub := by
  have h : 0 < GSWQuadraticPreimageParameters.growth k := by
    unfold GSWQuadraticPreimageParameters.growth scale
    positivity
  unfold publicSamples
  omega

/-- One polynomial-size observer meets the rank condition for the larger native
blocks, yet every polynomial bound on distinct translates fails even for the
smaller native blocks. Both statements hold on the same family of games. -/
theorem separation :
    ∃ (f : ∀ i, ViewObserver i) (P : Polynomial ℕ),
      Small f P ∧ Admits (fun i ↦ dimension (atRoot i)) f ∧
      ∀ J : Polynomial ℕ, ∀ᶠ i in atTop, ∀ b T, cubic (atRoot i) ≤ T.card →
        ¬Patterns i (J.eval i) (f i) b T := by
  let c : ∀ i, Fin (publicSamples i) := fun i ↦ ⟨0,lt_of_lt_of_le (by decide) (public_two i)⟩
  let e : ∀ i, Fin (publicSamples i) := fun i ↦ ⟨1,public_two i⟩
  let H := fun i (b : Correction.Affine.Body i) ↦ low i (b (publicColumn (native i)
    (n := dimension i) (c i)))
  refine ⟨fun i ↦ reader i (c i) (e i) (H i),gateBound 0,?_,
    admits_of_rank dimension (fun _ ↦ le_rfl) (2*size) _ ?_,
    reader_no_patterns c e (fun _ ↦ by simp [c,e]) H⟩
  · intro i
    refine reader_size i _ _ _ _ ?_
    rw [Polynomial.eval_zero]
    exact read_body i _
  intro i b T
  rw [Polynomial.eval_mul,Polynomial.eval_ofNat,size_eq]
  exact reader_rank i _ _ _ b T

end FormalProof4FHE.LWE.GSWOneCircular.DisplacedRank
