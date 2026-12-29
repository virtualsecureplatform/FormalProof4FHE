import FormalProof4FHE.LWE.GSWOneCircularAnchoredHintComparison

/-! # An ordinary challenge with alternating observations for every polynomial test -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.AnchoredHint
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
open Mini.Remix (atRoot smaller)
open NativeTriangle (DimFamily)
open Recycle (rows encode)
open PrecisionGates (twoWidths twoWidths_fits)
open AlternatingHint (hint answer)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Shared.Bridge (prefix_law firstCols)
open GSWQuadraticPreimage (splitEquiv)

/-! ## The finite inequality with a secret-dependent label -/

section

variable (i : ℕ) {d n : ℕ}
local notation "N" => Nat.choose (d+1) 2
local notation "G₀" => Matrix (Fin d) (Fin (Nat.choose (d+1) 2)) (Associated.Tape i)
local notation "narrowAt" u:arg s:arg => Tangent.Twin.fixed (narrow i) u s
local notation "Extra" => Fin (Nat.choose (d+1) 2) → ZMod (modulus i)
local notation "Duo" => BatchTranscript (ZMod (modulus i)) (d+1) (Nat.choose (d+1) 2) ×
  BatchTranscript (ZMod (modulus i)) (d+1) (Nat.choose (d+1) 2) → ProbComp Bool
local notation "All" => BatchTranscript (ZMod (modulus i)) d (count i)
local notation "Wire" => NativeCoupled.joint
  (batch (modulus i) (d+1) (Nat.choose (d+1) 2) (width i))
local notation "In" => batch (modulus i) d (count i) (width i)
local notation "Seen" a:arg G:arg D:arg => observer a (extra i G) D

abbrev Test := Duo
abbrev signs := Wire

noncomputable def deltaAtKey (b : ℕ) (s : Bits d) (D : Duo) :=
  experiment i b s true (fun z ↦ Pr[= true | D z].toReal) -
    experiment i b s false (fun z ↦ Pr[= true | D z].toReal)

theorem change_eq (b : ℕ) (s : Bits d) (D : Duo) :
    deltaAtKey i b s D = 𝔼 G : G₀, 𝔼 a : Extra, (same (narrow i) s (Seen a G D) -
      mixed (narrow i) s (Seen a G D)) := by
  simp only [deltaAtKey,both,simulated,same,mixed,score,PartialSearch.event,observer,
    Finset.expect_sub_distrib,short,Bool.false_eq_true,ite_false,ite_true]

variable {L : Type} (z : Bits d → L) (D : L → Test i (d := d))

theorem finite (h : N+N ≤ count i) {ε : ℝ} {r : ℕ}
    (hd : ∀ l, Mixture Wire (D l) r)
    (he : ∀ K : L → (All) → ProbComp Bool,
      (∀ l, Mixture In (K l) (cost d N (width i) r)) →
      (𝔼 s, |score (narrowAt (count i) s) (K (z s)) - score ($ᵗ All) (K (z s))|) ≤ ε)
    (b : ℕ) :
    (𝔼 s, |deltaAtKey i b s (D (z s))|) ≤ ε + ε := by
  simp_rw [change_eq]
  refine (Finset.expect_le_expect fun s _ ↦ Finset.abs_expect_le _ _).trans ?_
  rw [Finset.expect_comm]
  refine Finset.expect_le Finset.univ_nonempty fun G _ ↦ ?_
  refine (Finset.expect_le_expect fun s _ ↦ Finset.abs_expect_le _ _).trans ?_
  rw [Finset.expect_comm]
  exact Finset.expect_le Finset.univ_nonempty fun a _ ↦
    bound (narrow i) (show modulus i = 2^width i by unfold modulus; rfl)
      h z D hd he a (extra i G)

end

/-! ## One leading bit and two shorter sets of ordinary samples -/

section

open Mini.Remix (square_bound index_negligible)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

structure Range where
  dim : ℕ → ℕ
  lower : ∀ i, twoWidths i ≤ dim i
  upper : ∀ i, dim i ≤ dimension i

def shortRange : Range := ⟨twoWidths,fun _ ↦ le_rfl,twoWidths_fits⟩
def nativeRange : Range := ⟨dimension,twoWidths_fits,fun _ ↦ le_rfl⟩

variable (u : Range) (k : ℕ)
local notation "idx" => atRoot k

def free := min (dimension k - 1) (u.dim idx)

theorem lower (hk : idx ≤ k) : NativeTriangle.dim k ≤ u.dim idx := by
  refine le_trans ?_ (u.lower idx)
  rw [NativeTriangle.dim_eq k hk]
  unfold twoWidths scale
  nlinarith [square_bound k]

def layout : DimFamily where
  len i := free u i + 1
  upper i := by
    have hn : 0 < dimension i := by rw [dim_formula]; positivity
    unfold free
    omega
  lower i hi := by
    have h := lower u i hi
    have h' : NativeTriangle.dim i ≤ dimension i := min_le_left _ _
    unfold free
    omega

def lifted (s : Bits (free u k)) : Bits ((layout u).len k) := attachOne s

theorem shorter : ∀ᶠ i in atTop, atRoot i < i := by
  filter_upwards [eventually_ge_atTop 16] with i hi
  have ht : 4 ≤ i.sqrt := Nat.le_sqrt.mpr hi
  unfold atRoot
  nlinarith [Nat.sqrt_le i]

theorem match_size (hk : idx < k) : free u k = u.dim idx := by
  refine min_eq_right (Nat.le_sub_one_of_lt ((u.upper idx).trans_lt ?_))
  rw [dim_formula,dim_formula]
  exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left (Nat.succ_lt_succ hk) (by decide))
    (by decide)

theorem room (i d : ℕ) (hd : d ≤ dimension i) :
    (d+1).choose 2 + (d+1).choose 2 ≤ count i := by
  refine le_trans (b := (dimension i + 1) * dimension i) ?_ ?_
  · rw [Nat.choose_two_right,Nat.add_sub_cancel]
    exact le_trans (by omega : (d+1)*d/2 + (d+1)*d/2 ≤ (d+1)*d)
      (Nat.mul_le_mul (Nat.succ_le_succ hd) hd)
  unfold count
  rw [← rowPolynomial_eval]
  simp only [rowPolynomial,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_X,Polynomial.eval_ofNat,Polynomial.eval_one]
  rw [← dim_formula]
  apply le_trans _ (Nat.le_add_left _ _)
  rw [mul_comm]
  exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by positivity))

noncomputable def overhead :=
  let w : Polynomial ℕ := (Polynomial.X + 1)^2
  let a := w * (4*w+2)
  let n := (size+1)^2
  (size+1+1)*n*w*(w*(2*a)+a)

noncomputable def gatePoly (P : Polynomial ℕ) := overhead + overhead + NativeTable.rescale P

theorem gate_count (P : Polynomial ℕ) {d : ℕ} (hd : d ≤ dimension idx) :
    cost d ((d+1).choose 2) (width idx) (P.eval k) ≤ (gatePoly P).eval idx := by
  have h : (d+1).choose 2 ≤ (dimension idx + 1)^2 :=
    (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (Nat.succ_le_succ hd) _)
  simp only [gatePoly,cost,overhead,scaleCost,adder,width,scale,Polynomial.eval_add,
    Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_one,
    Polynomial.eval_ofNat,size_eq]
  exact Nat.add_le_add (Nat.add_le_add (by gcongr) (by gcongr))
    (NativeTable.rescale_bound k P)

end

/-! ## Conditional security for every polynomial test of the unshifted observations -/

section

open Mini.Remix (index_negligible)
variable (u : Range)
local notation "len" i:arg => free u i
local notation "Wire" i:arg => SplitSeed.signals (layout u) i
local notation "Trials" i:arg => NativeTriangle.Table (layout u) i ×
  NativeTriangle.Table (layout u) i → ProbComp Bool
local notation "fixed" i:arg s:arg t:arg a:arg =>
  AlternatingHint.fixed (layout u) i (lifted u i s) t a
local notation "base" i:arg => Bits (free u i)
local notation "amount" i:arg tag:arg F:arg =>
  AlternatingHint.advantageAt (layout u) (lifted u) i tag F
local notation "atKey" i:arg s:arg F:arg =>
  deltaAtKey (atRoot i) (width (atRoot i) - 2 * scale i) s F

theorem identify (i : ℕ) (s : base i) (F : Trials i) :
    score (fixed i s false true) F - score (fixed i s false false) F =
      atKey i s F := by
  rw [common,common]
  rfl

def Covered (i n r l : ℕ) (ε : ℝ) :=
  ∀ (L : Type) [Fintype L], Fintype.card L ≤ l →
    ∀ (z : Bits n → L) (F : L → Test (atRoot i) (d := n)),
      (∀ x, Mixture (signs (atRoot i) (d := n)) (F x) r) →
      (𝔼 s, |atKey i s (F (z s))|) ≤ ε

theorem cover (hl : Hard u.dim) (P J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, Covered i (len i) (P.eval i) (J.eval i) (ε i) := by
  obtain ⟨δ,he,h⟩ := NativeBlock.short_secure u.dim hl (gatePoly P) (NativeTable.rescale J)
  have hv := index_negligible he
  refine ⟨fun i ↦ δ (atRoot i) + δ (atRoot i),negligible_ofReal_add hv hv,?_⟩
  filter_upwards [shorter] with i hi
  rw [match_size u i hi]
  intro L inst hj z F hf
  apply finite _ z F (room _ _ (u.upper _)) hf
  intro K hk
  apply h _ L (hj.trans (NativeTable.rescale_bound i J)) z K
  intro y
  obtain ⟨I,hI,p,f,hp,ht,hf',he'⟩ := hk y
  exact ⟨I,hI,p,f,hp,ht,fun x ↦ (hf' x).budget (gate_count i P (u.upper _)),he'⟩

theorem labeled (hl : Hard u.dim) (P J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (L : Type) [Fintype L], Fintype.card L ≤ J.eval i →
        ∀ (z : (base i) → L) (F : L → (Trials i)),
          (∀ x, Mixture (Wire i) (F x) (P.eval i)) →
          (𝔼 s, |score (fixed i s false true) (F (z s)) -
            score (fixed i s false false) (F (z s))|) ≤ ε i := by
  obtain ⟨ε,he,h⟩ := cover u hl P J
  refine ⟨ε,he,?_⟩
  filter_upwards [h] with i hi
  intro L inst hj z F hf
  simp_rw [identify]
  exact hi L hj z F hf

theorem unshifted (hl : Hard u.dim) (P : Polynomial ℕ) (F : ∀ i, Trials i)
    (hf : ∀ᶠ i in atTop, Mixture (Wire i) (F i) (P.eval i)) :
    negligible (fun i ↦ ENNReal.ofReal (amount i false (F i))) := by
  obtain ⟨ε,he,h⟩ := labeled u hl P 1
  refine negligible_of_eventuallyLE ?_ he
  filter_upwards [h,hf] with i hi hv
  apply ENNReal.ofReal_le_ofReal
  exact (Finset.abs_expect_le _ _).trans
    (hi Unit (by simp) (fun _ ↦ ()) (fun _ ↦ F i) (fun _ ↦ hv))

theorem shifted_iff (hl : Hard u.dim) :
    Circular ↔ ∀ (P : Polynomial ℕ) (D : ∀ i, ViewObserver i), Small D P →
      negligible (fun i ↦ ENNReal.ofReal
        (amount i true (SplitSeed.judge (layout u) i (D i)))) :=
  AlternatingHint.shifted (layout u) (lifted u)
    (Tangent.Clique.Direct.MaskCell.Block.Dimension.raise_dimension u.upper hl)

theorem shifted_suffices (hl : Hard u.dim)
    (hs : ∀ (P : Polynomial ℕ) (F : ∀ i, Trials i),
      (∀ᶠ i in atTop, Mixture (Wire i) (F i) (P.eval i)) →
      negligible (fun i ↦ ENNReal.ofReal (amount i true (F i)))) :
    Circular :=
  AlternatingHint.linear (layout u) (lifted u)
    (Tangent.Clique.Direct.MaskCell.Block.Dimension.raise_dimension u.upper hl) hs

end

end FormalProof4FHE.LWE.GSWOneCircular.AnchoredHint
