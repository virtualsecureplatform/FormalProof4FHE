import FormalProof4FHE.LWE.GSWOneCircularMaskSectionsRows

/-! # Selecting a mask test with all exterior bits and a short label -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.MaskSections
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
open Extrapolate (score)
open TFHE.NoiseBounds
open SpareEvents (centeredAt)
open NativeSpread (finite_swap)
open NativePublic (run)
open NativeHints (record)
open InsideKey (assemble)
open MaskExchange (swap)
open FreshFactors (draw)
open Mini.Remix (atRoot smaller)
open PrecisionGates (twoWidths twoWidths_fits)

/-! ## Embedding a uniform secret on the chosen rows -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "Y" => Affine.Body k
local notation "Raw" => HelperEntropy.Observation k → ProbComp Bool
local notation "mid" => NativePublic.run (fresh k)

local notation "Rows" => Finset (Fin (dimension k))
local notation "out" T:arg => NativeHints.Label k T
local notation "inside" T:arg => {i : Fin (dimension k) // i ∈ T} → Bool

variable {L : Type} [Fintype L]
local notation "price" m:arg d:arg B:arg => 2 * ((m:ℝ)^2 * (B * (8 * ((2:ℝ)^scale k)^d)))
local notation "rate" t:arg m:arg d:arg B:arg =>
  Real.sqrt ((Fintype.card L : ℝ) * (2 * ((m:ℝ)^2 *
    (B * (8 * ((2:ℝ)^scale k)^d)))) / (2:ℝ)^t)
variable {m d : ℕ} {B : ℝ}

def embed (U : Rows) (e : out U) (x : inside U) := retain k U (assemble k U e x)

theorem undo (U : Rows) (e : out U) (x : inside U) :
    InsideKey.restrict k U (embed k U e x) = x := by
  funext i
  simp [InsideKey.restrict,embed,retain,InsideKey.assemble,i.property]

theorem injective (U : Rows) (e : out U) : Function.Injective (embed k U e) :=
  Function.LeftInverse.injective (g := InsideKey.restrict k U) (undo k U e)

theorem sum_le (U : Rows) (e : out U) (g : Ks → ℝ) :
    (∑ x, (g (embed k U e x))^2) ≤ ∑ s, g s ^ 2 := by
  have ht := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ (Finset.univ.image (embed k U e))) (f := fun s ↦ g s ^ 2)
    (fun _ _ _ ↦ sq_nonneg _)
  rw [Finset.sum_image (injective k U e).injOn] at ht
  exact ht

theorem amount (hk : 1 ≤ k) (hb : 0 ≤ B) (U : Rows) (e : out U)
    (F : Raw) (hf : ColumnProducts.Access k F m d B) (V : (inside U) → Y) :
    (∑ x, centeredAt k (embed k U e x) (V x) F ^ 2) ≤ price m d B := by
  have ht := ColumnProducts.square k hk hb hf (V ∘ InsideKey.restrict k U)
  have hh := (sum_le k U e (fun s ↦ centeredAt k s (V (InsideKey.restrict k U s)) F)).trans ht
  simpa only [undo] using hh

theorem selected (hk : 1 ≤ k) (hb : 0 ≤ B) (U : Rows) (e : out U)
    (a : (inside U) → L) (F : L → Raw) (hf : ∀ l, ColumnProducts.Access k (F l) m d B)
    (V : (inside U) → Y) :
    (𝔼 x, |centeredAt k (embed k U e x) (V x) (F (a x))|) ≤ rate U.card m d B := by
  apply Real.le_sqrt_of_sq_le
  refine (HelperEntropy.square_mean Finset.univ_nonempty _).trans ?_
  rw [Fintype.expect_eq_sum_div_card]
  simp only [sq_abs,Fintype.card_fun,Fintype.card_coe,Fintype.card_bool,Nat.cast_pow,
    Nat.cast_ofNat]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine le_trans (b := ∑ x, ∑ l, centeredAt k (embed k U e x) (V x) (F l) ^ 2)
    (Finset.sum_le_sum fun x _ ↦ Finset.single_le_sum
      (f := fun l ↦ centeredAt k (embed k U e x) (V x) (F l) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (a x))) ?_
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum fun l _ ↦ amount k hk hb U e (F l) (hf l) V).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

theorem compare (hk : 1 ≤ k) (hb : 0 ≤ B) (U : Rows) (e : out U)
    (a : (inside U) → L) (F : L → Raw) (hf : ∀ l, ColumnProducts.Access k (F l) m d B)
    (V Z : (inside U) → Y) :
    (𝔼 x, |mid (embed k U e x) (0,V x) (F (a x)) -
      mid (embed k U e x) (0,Z x) (F (a x))|) ≤ 2 * rate U.card m d B := by
  rw [two_mul]
  refine le_trans ?_ (add_le_add (selected k hk hb U e a F hf V) (selected k hk hb U e a F hf Z))
  rw [← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun x _ ↦ ?_
  unfold SpareEvents.centeredAt
  rw [abs_sub_comm (mid (embed k U e x) (0,Z x) _)]
  exact abs_sub_le _ _ _

end

/-! ## Bounding the conditional gap at a prescribed set bit -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "Y" => Affine.Body k
local notation "Raw" => HelperEntropy.Observation k → ProbComp Bool
local notation "phaseOf" => Bits (dimension k) → Affine.Body k

local notation "Pos" => Fin (dimension k)
local notation "Rows" => Finset (Fin (dimension k))
local notation "rest" => NativeHints.record k
local notation "out" T:arg => NativeHints.Label k T
local notation "inside" T:arg => {i : Fin (dimension k) // i ∈ T} → Bool

variable {L : Type} [Fintype L]
local notation "rate" t:arg m:arg d:arg B:arg =>
  Real.sqrt ((Fintype.card L : ℝ) * (2 * ((m:ℝ)^2 *
    (B * (8 * ((2:ℝ)^scale k)^d)))) / (2:ℝ)^t)
variable {m d : ℕ} {B : ℝ}

local notation "chosen" T:arg a:arg s:arg => (NativeHints.record k T s, a s)
local notation "diff" s:arg v:arg z:arg F:arg =>
  |NativePublic.run (fresh k) s (0,v) F - NativePublic.run (fresh k) s (0,z) F|

def Active (U : Rows) (p : Pos) (F : Raw) (m d : ℕ) (B : ℝ) :=
  ∀ A, ColumnProducts.Access k (F ∘ display k U p A) m d B

theorem fixed_bit (hk : 1 ≤ k) (hb : 0 ≤ B) (U : Rows) (e : out U) (p : Pos)
    (hp : ∀ x, assemble k U e x p = true)
    (a : (inside U) → L) (F : L → Raw) (hf : ∀ l, Active k U p (F l) m d B)
    (V Z : (inside U) → Y) :
    (𝔼 x, diff (assemble k U e x) (V x) (Z x) (F (a x))) ≤ 2 * rate U.card m d B := by
  have he (x : inside U) (v : Y) := average_at k U p _ (hp x) v (F (a x))
  simp only [he,← Finset.expect_sub_distrib]
  refine (Finset.expect_le_expect fun x _ ↦ Finset.abs_expect_le _ _).trans ?_
  rw [Finset.expect_comm]
  apply Finset.expect_le Finset.univ_nonempty
  intro A _
  exact compare k hk hb U e a (fun l ↦ F l ∘ display k U p A) (fun l ↦ hf l A)
    (fun x ↦ V x + exterior k U A (assemble k U e x))
    (fun x ↦ Z x + exterior k U A (assemble k U e x))

theorem same_exterior (U T : Rows) (h : U ⊆ T) (i : Pos) (hi : i ∉ U) (e : out U)
    (x z : inside U) :
    rest T (assemble k U e x) = rest T (assemble k U e z) ∧
      assemble k U e x i = assemble k U e z i := by
  constructor
  · funext j
    have hj : j.val ∉ U := fun ht ↦ Finset.mem_compl.mp j.property (h ht)
    simp [record,InsideKey.assemble,hj]
  simp [InsideKey.assemble,hi]

theorem single (hk : 1 ≤ k) (hb : 0 ≤ B) (U T : Rows) (h : U ⊆ T) (p : Pos)
    (hp : p ∉ U) (a : Ks → L) (F : out T × L → Raw)
    (hf : ∀ l, Active k U p (F l) m d B) (V Z : phaseOf) :
    (𝔼 s, if s p then diff s (V s) (Z s) (F (chosen T a s)) else 0) ≤
      2 * rate U.card m d B := by
  rw [InsideKey.uniform k U]
  apply Finset.expect_le Finset.univ_nonempty
  intro e _
  let z : inside U := fun _ ↦ false
  let y := assemble k U e z
  have he (x : inside U) := same_exterior k U T h p hp e x z
  cases hs : y p with
  | false =>
    have hx (x : inside U) : assemble k U e x p = false := (he x).2.trans hs
    simp only [hx,Bool.false_eq_true,ite_false,Finset.expect_const Finset.univ_nonempty]
    positivity
  | true =>
    have hx (x : inside U) : assemble k U e x p = true := (he x).2.trans hs
    simp only [hx,ite_true,fun x ↦ (he x).1]
    exact fixed_bit k hk hb U e p hx (fun x ↦ a (assemble k U e x))
      (fun l ↦ F (rest T y,l)) (fun l ↦ hf (rest T y,l))
      (fun x ↦ V (assemble k U e x)) (fun x ↦ Z (assemble k U e x))

end

/-! ## Removing the choice of a set bit -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "Y" => Affine.Body k
local notation "Raw" => HelperEntropy.Observation k → ProbComp Bool
local notation "mid" => NativePublic.run (fresh k)
local notation "phaseOf" => Bits (dimension k) → Affine.Body k

local notation "Pos" => Fin (dimension k)
local notation "Rows" => Finset (Fin (dimension k))
local notation "out" T:arg => NativeHints.Label k T

variable {L : Type} [Fintype L]
local notation "types" => (Fintype.card L : ℝ)
local notation "price" m:arg d:arg B:arg => 2 * ((m:ℝ)^2 * (B * (8 * ((2:ℝ)^scale k)^d)))
variable {m d : ℕ} {B : ℝ}

local notation "chosen" T:arg a:arg s:arg => (NativeHints.record k T s, a s)
local notation "diff" s:arg v:arg z:arg F:arg =>
  |NativePublic.run (fresh k) s (0,v) F - NativePublic.run (fresh k) s (0,z) F|

open ErasedRows (Off)

theorem unit (s : Ks) (F : Raw) (v z : Y) : diff s v z F ≤ 1 := by
  have he (w : Y) : mid s (0,w) F ∈ Set.Icc (0:ℝ) 1 := by
    unfold NativePublic.run
    exact ⟨ENNReal.toReal_nonneg,(ENNReal.toReal_mono ENNReal.one_ne_top
      probOutput_le_one).trans_eq ENNReal.toReal_one⟩
  exact abs_sub_le_iff.mpr ⟨(sub_le_self _ (he z).1).trans (he v).2,
    (sub_le_self _ (he v).1).trans (he z).2⟩

theorem sum_bound (T : Rows) (g : Ks → ℝ) (hg : ∀ s, g s ∈ Set.Icc (0:ℝ) 1)
    {δ : ℝ} (hh : ∀ p ∈ T, (𝔼 s, if s p then g s else 0) ≤ δ) :
    (𝔼 s, g s) ≤ (1/2:ℝ)^T.card + T.card * δ := by
  have he (s : Ks) : g s ≤ (if Off k T s then (1:ℝ) else 0) +
      ∑ p ∈ T, if s p then g s else 0 := by
    have hn (p : Pos) : 0 ≤ if s p then g s else 0 := by split; exact (hg _).1; exact le_rfl
    split
    · exact (hg s).2.trans (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ hn _))
    rename_i ho
    unfold ErasedRows.Off at ho
    push Not at ho
    obtain ⟨i,hi,hs⟩ := ho
    rw [zero_add]
    exact le_trans (by simp [hs]) (Finset.single_le_sum (f := fun p ↦ if s p then g s else 0)
      (fun p _ ↦ hn p) hi)
  refine (Finset.expect_le_expect fun s _ ↦ he s).trans ?_
  rw [Finset.expect_add_distrib,Finset.expect_sum_comm]
  apply add_le_add
  · refine le_of_eq ?_
    rw [div_pow,one_pow,eq_div_iff (by positivity),mul_comm,
      ErasedRows.condition k T (fun _ ↦ 1),Finset.expect_const Finset.univ_nonempty]
  exact (Finset.sum_le_sum hh).trans_eq (by rw [Finset.sum_const,nsmul_eq_mul])

def Access (T : Rows) (F : Raw) (m d : ℕ) (B : ℝ) :=
  ∀ p ∈ T, Active k (T.erase p) p F m d B

noncomputable def error (t m d : ℕ) (B M : ℝ) :=
  (1/2:ℝ)^t + t * (2 * Real.sqrt (M * (price m d B) / (2:ℝ)^(t-1)))

theorem finite (hk : 1 ≤ k) (hb : 0 ≤ B) (T : Rows)
    (a : Ks → L) (F : out T × L → Raw) (hf : ∀ l, Access k T (F l) m d B) (V Z : phaseOf) :
    (𝔼 s, diff s (V s) (Z s) (F (chosen T a s))) ≤ error k T.card m d B types := by
  refine sum_bound k T _ (fun s ↦ ⟨abs_nonneg _,unit k s _ _ _⟩) ?_
  intro p hp
  have ht := single k hk hb (T.erase p) T (Finset.erase_subset _ _) p
    (Finset.notMem_erase _ _) a F (fun l ↦ hf l p hp) V Z
  rw [Finset.card_erase_of_mem hp] at ht
  exact ht

end

end FormalProof4FHE.LWE.GSWOneCircular.MaskSections
