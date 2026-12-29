import FormalProof4FHE.LWE.GSWOneCircularResponsePadCover

/-! # Privacy of the whole table from the first padded response -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ResponsePad
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open ActiveSet (Full)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FreeSet (aux index rounds)

open IntervalCover.Circuit.Gates.Decode (budget)
open TableParity (Tags)

open FixedBlock (fixed)

/-! ## Uniform bounds at the auxiliary security parameter -/

section

open Tangent.Clique.Direct.Flip.Original (size size_eq)
open FixedBlock (Blocks)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

abbrev Steps := ∀ i, ZMod (modulus (index i))
local notation "χ" i:arg => narrow (index i)
local notation "Z" i:arg => IntervalOrdinary.correction i
local notation "Cols" i:arg => Fin (Nat.choose (aux i) 2)
local notation "rate" i:arg => FirstMask.price (aux i) (Nat.choose (aux i) 2) (width (index i))
local notation "α" i:arg => (2:ZMod (modulus (index i)))^(width (index i) - width (index i)/3)

def height : Steps := fun i ↦ α i

def Game (U : Blocks) (H : Steps) := ∀ P : Polynomial ℕ,
  ∃ δ : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (δ i)) ∧
    ∀ᶠ i in atTop, 0 ≤ δ i ∧ ∀ c : Cols i, c.val = 0 →
      Protected (fixed (χ i) (Z i) (U i)) (H i) c (P.eval i) (δ i)

noncomputable def charge (P : Polynomial ℕ) :=
  (size+7) * FirstMask.budget 0 + P

theorem cost (P : Polynomial ℕ) (i : ℕ) (U : Finset (Fin (aux i))) :
    (U.card+1)*(rate i) + (6*(rate i)+P.eval i) ≤ (charge P).eval i := by
  have ht : U.card ≤ dimension i := (show U.card ≤ aux i by simpa using U.card_le_univ).trans
    (IntervalTriangle.room i)
  have hp := FirstMask.bound i 0
  unfold FirstMask.gates at hp
  simp only [charge,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_ofNat,size_eq]
  rw [← add_assoc,← add_mul,add_assoc]
  exact Nat.add_le_add_right (Nat.mul_le_mul (by omega) (by omega)) _

theorem uniform_bound {Z₀ : Tags} (hp : TableParity.Private Z₀) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ i, 0 ≤ ε i ∧ TableParity.Near (χ i) (Z₀ i) ((charge P).eval i) (ε i) := by
  choose F hf hm using fun i ↦ TableParity.maximum (χ i) (Z₀ i) ((charge P).eval i)
  exact ⟨_,hp _ F hf,fun i ↦ ⟨abs_nonneg _,hm i⟩⟩

theorem necessary (U : Blocks) (H : Steps) (Q : Polynomial ℕ)
    (hu : ∀ᶠ i in atTop, 2^(U i).card ≤ Q.eval i) (hp : IntervalTriangle.Private) :
    Game U H := by
  intro P
  obtain ⟨ε,he,hn⟩ := uniform_bound (Z₀ := IntervalOrdinary.correction) hp P
  refine ⟨_,scaled Q (negligible_ofReal_add he he),?_⟩
  filter_upwards [hu] with i hi
  have h := (hn i).1
  refine ⟨by positivity,fun c _ F hf ↦ ?_⟩
  have hq : (2:ℝ)^(U i).card ≤ (↑(Q.eval i:ℕ):ℝ) := by exact_mod_cast hi
  have hh := near (χ i) (Z i) (U i) (H i) c (r := P.eval i)
    (TableParity.near_le _ _ (by have := cost P i (U i); omega) (hn i).2) _ hf
  exact hh.trans (mul_le_mul_of_nonneg_right hq (by positivity))

theorem first (i : ℕ) (hr : 1 ≤ rounds i) : ∃ c : Cols i, c.val = 0 := by
  have hd : 2 ≤ aux i := (show 2 ≤ 2 * rounds i by omega).trans
    (Nat.le_mul_of_pos_right _ (by unfold width scale; positivity))
  exact ⟨Triangle.rank (⟨0,by omega⟩ : Fin (aux i)) ⟨1,by omega⟩ (by change (0:ℕ) < 1; decide),rfl⟩

end

/-! ## One high response comparison characterizes full table privacy -/

section

open Tangent.Clique.Direct.Flip.Original (size size_eq)
open FixedBlock (Blocks)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
local notation "χ" i:arg => narrow (index i)
local notation "Z" i:arg => IntervalOrdinary.correction i
local notation "rate" i:arg => FirstMask.price (aux i) (Nat.choose (aux i) 2) (width (index i))
local notation "regular" => OuterLWE.Secure index aux

theorem scaled_tags (i : ℕ) {H : Steps} (hh : H i ∣ height i) (s : Bits (aux i)) :
    ∃ v, (Z i) s = H i • v := by
  obtain ⟨v,hv⟩ := multiple (k := index i) (width (index i) - width (index i)/3) s
  obtain ⟨y,hy⟩ := hh
  refine ⟨y • v,?_⟩
  unfold IntervalOrdinary.correction
  rw [hv,← mul_smul,← hy]
  rfl

theorem sufficient (hl : regular) {U : Blocks} {H : Steps}
    (hh : ∀ᶠ i in atTop, H i ∣ height i) (hp : Game U H) : IntervalTriangle.Private := by
  intro P F hf
  obtain ⟨δ,hd,ht⟩ := hp (charge P)
  obtain ⟨ε,he,hn⟩ := uniform_bound (TableParity.ordinary hl) P
  have hh₀ := negligible_ofReal_add hd hd
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add
    (scaled (size^2*4) (negligible_ofReal_add hh₀ hh₀)) he)
  filter_upwards [ht,hh,FreeSet.ready] with i hi hz hr
  obtain ⟨c,hc⟩ := first i hr.2.1
  have hd₀ := hi.1
  have hc₀ := cost P i (U i)
  have hv : Protected (IntervalTriangle.source i) (H i) c (6*(rate i)+P.eval i) (δ i+δ i) := by
    refine restore (χ i) (Z i) (U i) _ c (fun j ↦ FirstMask.translation j _) ?_
    intro G hg
    exact hi.2 c hc G (budget hg hc₀)
  have hq := finite (χ i) (Z i) (H i) c (fun j ↦ FirstMask.translation j _)
    (covering _ _) (scaled_tags i hz) (r := P.eval i) hv (TableParity.near_le _ _
      (by omega) (hn i).2) (F i) (hf i)
  apply ENNReal.ofReal_le_ofReal
  simp only [Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_pow,size_eq,
    Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,mul_one,mul_assoc]
  have hm : ((Nat.choose (aux i) 2:ℕ):ℝ) ≤ (dimension i:ℝ)^2 := by
    exact_mod_cast (Nat.choose_le_pow (aux i) 2).trans (Nat.pow_le_pow_left
      (IntervalTriangle.room i) _)
  simp only [mul_one] at hm
  exact hq.trans (add_le_add (mul_le_mul_of_nonneg_right hm (by positivity)) le_rfl)

theorem full (hl : regular) {U : Blocks} {H : Steps}
    (hh : ∀ᶠ i in atTop, H i ∣ height i) (hp : Game U H) : Full :=
  IntervalTriangle.sufficient hl (sufficient hl hh hp)

theorem private_iff (hl : regular) (U : Blocks) (H : Steps)
    (hh : ∀ᶠ i in atTop, H i ∣ height i) (Q : Polynomial ℕ)
    (hu : ∀ᶠ i in atTop, 2^(U i).card ≤ Q.eval i) :
    IntervalTriangle.Private ↔ Game U H :=
  ⟨necessary U H Q hu,sufficient hl hh⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.ResponsePad
