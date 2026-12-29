import FormalProof4FHE.LWE.GSWOneCircularRowCenterBounds

/-! # Security from a finite common approximation of all row experiments -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.RowCenter
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction hiding fixed
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open IntervalCover (noise)
open DigitSlice (Observers)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FreeSet (aux)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open TriangleCenter (yes)
open CoupledVote (actual reference)
open HiddenRow (trial)

/-! ## A common finite approximation for all row experiments -/

section

variable (k : ℕ)
local notation "B" => narrowPrecision (FreeSet.index k)
local notation "v" => 2^(width (FreeSet.index k)/3)
local notation "offer" => ViewObserver k
local notation "adv" => GSWOneCircular.advantage (native k) (dimension k) (publicSamples k)
  (IntervalCover.noise k)
local notation "Tr" => IntervalTriangle.Table k
local notation "cost" => IntervalTriangle.cost k
local notation "J" => FreeSet.index k
local notation "d" => aux k
local notation "Ks" => Bits (aux k)
local notation "Ys" => Fin (Nat.choose (aux k) 2) → ZMod (modulus (FreeSet.index k))
local notation "profile" => Fin (aux k) → ℝ

theorem endpoints (F : offer) {x y : Bool} (hn : x ≠ y) :
    adv F = |center k F x - center k F y| + |center k F x - center k F y| := by
  have hh (a c : ℝ) (i j : Bool) (he : i ≠ j) :
      |a-c| = |(if i then c else a) - (if j then c else a)| := by
    cases i <;> cases j <;> simp_all only [ne_eq,not_true_eq_false,Bool.false_eq_true,
      ↓reduceIte,abs_sub_comm c a]
  rw [← CoupledVote.identity k F,CoupledVote.gap,
    hh (yes (actual k F)) (yes (reference k F)) _ _ hn]
  rfl

/-- A code common to all possible row choices. For each short secret
it suffices to approximate in mean on one bounded error tape. -/
def Fits (F : offer) (ε : ℝ) :=
  ∃ (I : Type) (_ : Fintype I) (label : Tr → I) (a : I → profile),
    Fintype.card I < 2^d ∧
    ∀ s : Ks, ∃ e : Ys,
      (∀ j, (LatticeCrypto.centeredRepr (e j)).natAbs ≤ B) ∧
      (expectation (trial k s e) fun X ↦
        ∑ p, |values k F X p - a (label X) p|) ≤ ε

theorem pointwise (F : offer) {ε : ℝ} {I : Type} [Fintype I]
    (label : Tr → I) (a : I → profile)
    (hi : Fintype.card I < 2^d)
    (ha : ∀ X, ∑ p, |values k F X p - a (label X) p| ≤ ε) :
    Fits k F ε := by
  refine ⟨I,inferInstance,label,a,hi,fun s ↦ ⟨0,?_,?_⟩⟩
  · intro j
    simpa only [Pi.zero_apply,Nat.cast_zero] using
      (centeredRepr_natCast_natAbs_le (q := modulus J) 0).trans (Nat.zero_le B)
  exact (Span.mono_E _ ha).trans_eq (expectation_const _ _)

theorem approximate {X I : Type} [Fintype X] (μ : ProbComp X) {m : ℕ}
    (y : Fin m → ℝ) (vec : X → Fin m → ℝ) (label : X → I) (a : I → Fin m → ℝ)
    {δ ε : ℝ}
    (hd : (expectation μ fun x ↦ ∑ j, |vec x j - y j|) ≤ δ)
    (ha : (expectation μ fun x ↦ ∑ j, |vec x j - a (label x) j|) ≤ ε) :
    ∃ i, ∀ j, |y j - a i j| ≤ δ + ε := by
  have hh := add_le_add hd ha
  rw [← expectation_add] at hh
  obtain ⟨x,hx⟩ := witness _ _ _ hh
  refine ⟨label x,fun p ↦ (abs_sub_le _ (vec x p) _).trans (le_trans ?_ hx)⟩
  rw [abs_sub_comm (y p)]
  exact add_le_add (Finset.single_le_sum (f := fun j ↦ |vec x j - y j|)
    (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ p))
    (Finset.single_le_sum (f := fun j ↦ |vec x j - a (label x) j|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ p))

theorem representatives (hv : B ≤ v) (F : offer) {I : Type} (label : Tr → I) (a : I → profile)
    (ε : ℝ) (s : Ks) (e : Ys)
    (he : ∀ j, (LatticeCrypto.centeredRepr (e j)).natAbs ≤ B)
    (ha : (expectation (trial k s e) fun X ↦ ∑ p, |values k F X p - a (label X) p|) ≤ ε) :
    ∃ i, ∀ p, |center k F (s p) - a i p| ≤ (d:ℝ)*cost + ε := by
  exact approximate (trial k s e) (fun p ↦ center k F (s p)) (values k F) label a
    (everywhere k hv F s e he) ha

theorem finite (hv : B ≤ v) (F : offer) {ε : ℝ} (h : Fits k F ε) :
    adv F ≤ 4 * ((d:ℝ)*cost + ε) := by
  obtain ⟨I,inst,label,a,hi,ha⟩ := h
  have hh (s : Ks) : ∃ i, ∀ p, |center k F (s p) - a i p| ≤ (d:ℝ)*cost + ε := by
    obtain ⟨e,he,hc⟩ := ha s
    exact representatives k hv F label a ε s e he hc
  choose f hf using hh
  have hc : Fintype.card I < Fintype.card (Ks) := by
    simpa only [Bits,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] using hi
  obtain ⟨s,t,hst,heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hc
  obtain ⟨p,hp⟩ : ∃ p, s p ≠ t p := Function.ne_iff.mp hst
  have hs := hf s p
  rw [heq] at hs
  have ht := hf t p
  rw [abs_sub_comm] at ht
  have hu := (abs_sub_le _ _ _).trans (add_le_add hs ht)
  rw [endpoints k F hp]
  linarith

end

/-! ## Security from joint approximation of row experiments -/

section

variable (k : ℕ)
local notation "offer" => ViewObserver k
local notation "d" => aux k

def Short (F : offer) :=
  Fintype.card (Set.range (values k F)) < 2^d

theorem exact_fit (F : offer) (h : Short k F) : Fits k F 0 := by
  refine pointwise k F (fun X ↦ ⟨_,X,rfl⟩) (fun y : Set.range (values k F) ↦ y.val) h ?_
  intro X
  simp

end

theorem secure (F : Observers) {ε : ℕ → ℝ}
    (he : negligible (fun i ↦ ENNReal.ofReal (ε i)))
    (h : ∀ᶠ i in atTop, Fits i (F i) (ε i)) : DigitSlice.Secure noise F := by
  have hδ := negligible_ofReal_add scaled_cost he
  have h2 := negligible_ofReal_add hδ hδ
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add h2 h2)
  filter_upwards [h,IntervalTriangle.enough] with i hx hi
  exact ENNReal.ofReal_le_ofReal ((finite i hi _ hx).trans_eq (by ring))

theorem short (F : Observers) (h : ∀ᶠ i in atTop, Short i (F i)) :
    DigitSlice.Secure noise F := by
  refine secure F (ε := fun _ ↦ 0) ?_ (h.mono fun i hi ↦ exact_fit i _ hi)
  simp only [ENNReal.ofReal_zero]
  exact negligible_zero

theorem family :
    Operational.Reusable noise ∧
      ∀ F : Observers, (∀ᶠ i in atTop, Short i (F i)) → DigitSlice.Secure noise F :=
  ⟨Operational.interval_correct,short⟩

end FormalProof4FHE.LWE.GSWOneCircular.RowCenter
