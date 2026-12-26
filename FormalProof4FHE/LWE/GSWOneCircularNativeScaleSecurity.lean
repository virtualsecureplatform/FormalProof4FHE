import FormalProof4FHE.LWE.GSWOneCircularNativeTagSecurity

/-! # Security on each response fibre and at cubic binary LWE dimension -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeScale
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)

open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix
  (atRoot smaller square_bound poly_mono index_negligible)
open HelperEntropy (padding modulus_split)
open NativeBlock (Price pad pad_gate pad_real pad_fair)
open NativeResize (gate_bound gates movement hashCost hash_bound liftTest)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

/-! ## Lifting a binary LWE block of any smaller dimension -/

section

variable (k : ℕ) (d : ℕ → ℕ)
local notation "j" => atRoot k
local notation "V" => modulus (atRoot k)
local notation "q" => modulus k
local notation "U" => padding k
local notation "M" => count k
local notation "R" => count (atRoot k)
local notation "w" => width (atRoot k)
local notation "W" => width k
local notation "B" => narrowPrecision (atRoot k)

local notation "D" => d (atRoot k)
local notation "SmallBatch" => BatchTranscript (ZMod (modulus (atRoot k))) (d (atRoot k)) (count (atRoot k))
local notation "BigBatch" => BatchTranscript (ZMod (modulus k)) (d (atRoot k)) (count k)
local notation "Reader" => BatchTranscript (ZMod (modulus k)) (d (atRoot k)) (count k) → ProbComp Bool

theorem compile (hd : D ≤ dimension j) (hk : j ≤ k) (P : Polynomial ℕ)
    {F : Reader} (hf : Mixture (batch q D M W) F (P.eval k)) :
    Mixture (batch V D R w) (liftTest U (fresh k) F) ((NativeResize.budget P).eval j) := by
  have h : w ≤ W := Nat.pow_le_pow_left (Nat.succ_le_succ hk) _
  have hh : Mixture (batch q D M (W-w+w)) F (P.eval k) := by rwa [Nat.sub_add_cancel h]
  have hm := NativeResize.mixture (r := R) (l := W-w) rfl (show V = 2^w by unfold modulus; rfl)
    (modulus_split k hk) (fresh k) hh
  rw [Nat.sub_add_cancel h] at hm
  have hc : gates D R M w W + P.eval k ≤ (NativeResize.budget P).eval j := by
    refine le_trans ?_ (gate_bound k hk P)
    unfold gates
    gcongr
  obtain ⟨I,hI,p,f,hp,hs,hg,he⟩ := hm
  exact ⟨I,hI,p,f,hp,hs,fun i ↦ (hg i).budget hc,he⟩

noncomputable def deviation (F : Reader) (s : Bits D) :=
  |score (Tangent.Twin.fixed (fresh k) M s) F - score ($ᵗ BigBatch) F|

noncomputable def minor (F : Reader) (s : Bits D) :=
  |score (Tangent.Twin.fixed (narrow j) R s) (liftTest U (fresh k) F) -
    score ($ᵗ SmallBatch) (liftTest U (fresh k) F)|

theorem compare (hd : D ≤ dimension j) (hk : j ≤ k) (F : Reader) (s : Bits D) :
    deviation k d F s ≤ (NativeResize.loss k + hashCost k) + (minor k d F s + hashCost k) := by
  have hr := NativeResize.real (r := R) (modulus_split k hk) (wideRadius k) (retries k) F s
    (narrow j) B (narrow_support_bound j)
  have hu := NativeResize.uniform (r := R) (modulus_split k hk) (fresh k) F
  have ha : Fintype.card (Recycle.Vec V D) ≤ V^(dimension j+1) := by
    rw [Fintype.card_fun,Fintype.card_fin,ZMod.card]
    exact Nat.pow_le_pow_right (NeZero.pos V) (by omega)
  have hb : Fintype.card (Recycle.Col V D) ≤ V^(dimension j+1) := by
    rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,ZMod.card,← pow_succ]
    exact Nat.pow_le_pow_right (NeZero.pos V) (by omega)
  have hl : Reduction.loss M (wideRadius k) (retries k) (movement D R U B) ≤
      NativeResize.loss k := by
    unfold NativeResize.loss Reduction.loss movement
    gcongr
  rw [abs_sub_comm] at hr
  exact (abs_sub_le _ _ _).trans (add_le_add (hr.trans (add_le_add hl (hash_bound k ha)))
    ((abs_sub_le _ _ _).trans (add_le_add le_rfl (hu.trans (hash_bound k hb)))))

theorem labeled (hd : ∀ i, d i ≤ dimension i) (hl : Hard d) (P J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (L : Type) [Fintype L], Fintype.card L ≤ J.eval i →
        ∀ (z : Bits (d (atRoot i)) → L)
          (F : L → BatchTranscript (ZMod (modulus i)) (d (atRoot i)) (count i) → ProbComp Bool),
          (∀ l, Mixture (batch (modulus i) (d (atRoot i)) (count i) (width i))
            (F l) (P.eval i)) →
          (𝔼 s, deviation i d (F (z s)) s) ≤ ε i := by
  let A := J.comp (Polynomial.X^2)
  obtain ⟨ε,he,h⟩ := NativeBlock.short_secure d hl (NativeResize.budget P) A
  refine ⟨_,negligible_ofReal_add (negligible_ofReal_add NativeResize.loss_small NativeResize.hash_small)
    (negligible_ofReal_add (index_negligible he) NativeResize.hash_small),?_⟩
  filter_upwards [smaller] with i hi
  intro L hL hJ z F hf
  have hj : J.eval i ≤ A.eval (atRoot i) := by
    unfold A
    rw [Polynomial.eval_comp,Polynomial.eval_pow,Polynomial.eval_X]
    exact poly_mono J (by have := square_bound i; omega)
  have ha := h _ L (hJ.trans hj) z (fun l ↦ liftTest (padding i) (fresh i) (F l))
    (fun l ↦ compile i d (hd _) hi P (hf l))
  refine (Finset.expect_le_expect (s := Finset.univ)
    (fun s _ ↦ compare i d (hd _) hi (F (z s)) s)).trans ?_
  simp only [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty]
  exact add_le_add le_rfl (add_le_add ha le_rfl)

theorem pricing (hd : ∀ i, d i ≤ dimension i) (hl : Hard d) (P J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, 0 ≤ ε i ∧
        Price i (fresh i) (d (atRoot i)) (P.eval i) (J.eval i) (ε i) := by
  obtain ⟨ε,he,h⟩ := labeled d hd hl (queryPoly P) J
  refine ⟨fun i ↦ max (ε i) 0,?_,?_⟩
  · simpa using he
  filter_upwards [h] with i hi
  refine ⟨le_max_right _ _,?_⟩
  intro e b L hL hj z F hf
  have hu := hi L hj z (fun l ↦ pad i e b (F l)) (fun l ↦ pad_gate i e b _ P (hf l))
  refine le_trans (le_of_eq (Finset.expect_congr rfl ?_)) (hu.trans (le_max_left _ _))
  intro a _
  exact congrArg abs (congrArg₂ (· - ·) (pad_real i (fresh i) e b a (F (z a)))
    (pad_fair i e b (F (z a))))

end

/-! ## A comparison inside each set of completions -/

section

variable (k : ℕ) (d : ℕ → ℕ)
local notation "Ks" => Bits (dimension k)
local notation "Body" => Correction.Affine.Body k
local notation "Pos" => Fin (dimension k)
local notation "Phase" => Bits (dimension k) → Correction.Affine.Body k
local notation "Flow" => Bits (dimension k) → Equiv.Perm (Correction.Affine.Body k)

local notation "D" => d (atRoot k)

variable (T : Finset (Fin (dimension k)))
local notation "Q" => StoredParity.signal (native k) (publicSamples k)
local notation "Cost" P:arg => Polynomial.eval k (queryPoly (NativeFixedBody.budget P))
open NativeSketch (charge reparametrize)
open NativeTag (OnMasks Reads move shift project disclose)
open Parity (combine flipBy)

theorem moves (s t : Ks) (b : Body) :
    move k T s (move k T t b) = move k T (combine s t) b := by
  have he : NativeTag.offset k T (combine s (NativeTag.tags k (move k T t b))) =
      NativeTag.offset k T (combine (combine s t) (NativeTag.tags k b)) := by
    apply NativeTag.offset_agree
    intro i hi
    change (s i ^^ NativeTag.tags k (move k T t b) i) = ((s i ^^ t i) ^^ NativeTag.tags k b i)
    rw [NativeTag.tags_move k T t b i hi]
    simp [Parity.combine]
  rw [move,NativeTag.project_move,he]
  rfl

/-- At a fixed response vector, compare the adjusted masks with uniform masks.
For a nonzero secret use a row p with s p = true. -/
noncomputable def bias (p : Pos) (f : ViewObserver k) (C : Phase) (s : Ks) (x : Body) :=
  |NativeSketch.residual k p f s (C s) x x|

theorem as_bias (p : Pos) (f : ViewObserver k) (C : Phase) (B : Flow) (x : Body) (s : Ks) :
    charge k p f C B x s = bias k p f C s (B s x) := by
  rw [charge,reparametrize,bias]

theorem each (P : Polynomial ℕ) {m a : ℕ} {δ : ℝ}
    (hp : Price k (fresh k) D (Cost P) m δ) (hδ : 0 ≤ δ)
    (ht : 2*D ≤ T.card) (hm : 2^a ≤ m)
    (p : Pos) (f : ViewObserver k) (hf : OnMasks k f (P.eval k)) (hr : Reads k T a f)
    (b : Body) :
    (𝔼 s, bias k p f Q s (move k T s b)) ≤ δ ∧
    (𝔼 s, bias k p f (fun _ ↦ 0) s b) ≤ δ := by
  have h := NativeTag.block k T ht hm f hr
  have hx := NativeTag.per_body k P hp hδ p f hf Q (shift k T) b (h b)
  have hy := NativeTag.per_body k P hp hδ p f hf _ _ b (NativeTag.zero_local k f Q _ h b)
  simp only [as_bias] at hx hy
  exact ⟨hx,hy⟩

theorem fibre (P : Polynomial ℕ) {m a : ℕ} {δ : ℝ}
    (hp : Price k (fresh k) D (Cost P) m δ) (hδ : 0 ≤ δ)
    (ht : 2*D ≤ T.card) (hm : 2^a ≤ m)
    (p : Pos) (f : ViewObserver k) (hf : OnMasks k f (P.eval k)) (hr : Reads k T a f)
    (b : Body) :
    (𝔼 s, 𝔼 t, bias k p f Q s (move k T t b)) ≤ δ := by
  have h (t : Ks) := (each k d T P hp hδ ht hm p f hf hr (move k T t b)).1
  have hu := Finset.expect_le Finset.univ_nonempty (fun t _ ↦ h t)
  rw [Finset.expect_comm] at hu
  refine le_trans (le_of_eq (Finset.expect_congr rfl ?_)) hu
  intro s _
  simp only [moves]
  exact (Fintype.expect_equiv (flipBy s) _ _ (fun _ ↦ rfl)).symm

/-- One error estimate applies to all projected response vectors, pivots,
subsets of the prescribed size, and allowed circuits. -/
theorem all_fibres (hd : ∀ i, d i ≤ dimension i) (hl : Hard d) (P J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (Z : Finset (Fin (dimension i))) (a : ℕ),
        2*d (atRoot i) ≤ Z.card → 2^a ≤ J.eval i →
        ∀ p (f : ViewObserver i), OnMasks i f (P.eval i) → Reads i Z a f →
        ∀ b, (𝔼 s, 𝔼 t, bias i p f (StoredParity.signal (native i) (publicSamples i)) s
          (move i Z t b)) ≤ ε i := by
  obtain ⟨ε,hε,h⟩ := pricing d hd hl (queryPoly (NativeFixedBody.budget P)) J
  refine ⟨ε,hε,?_⟩
  filter_upwards [h] with i hi
  intro T a ht hm p f hf hr b
  exact fibre i d T P hi.2 hi.1 ht hm p f hf hr b

end

/-! ## A smaller projection under cubic binary LWE -/

section

variable (k : ℕ) (d : ℕ → ℕ)
local notation "N" => dimension k
local notation "Body" => Correction.Affine.Body k
local notation "Pos" => Fin (dimension k)

local notation "D" => d (atRoot k)

variable (T : Finset (Fin (dimension k)))
open NativeSketch (charge reparametrize)
open NativeTag (OnMasks Reads move shift project disclose)
open Parity (combine flipBy)

def first : Finset Pos :=
  Finset.univ.map (Fin.castLEEmb (Nat.min_le_right (2*D) N))

theorem first_card (hd : ∀ i, d i ≤ dimension i) :
    ∀ᶠ i in atTop, (first i d).card = 2*d (atRoot i) := by
  filter_upwards [NativeTag.first_card] with i hi
  have hx := Finset.card_le_univ (NativeTag.first i)
  rw [Fintype.card_fin,hi] at hx
  have h := hd (atRoot i)
  rw [first,Finset.card_map,Finset.card_univ,Fintype.card_fin,min_eq_left (by omega)]

theorem secure (hd : ∀ i, d i ≤ dimension i) (hl : Hard d)
    (P J : Polynomial ℕ) (f : ∀ i, ViewObserver i)
    (hf : ∀ᶠ i in atTop, OnMasks i (f i) (P.eval i))
    (ha : ∀ᶠ i in atTop, ∃ (Z : Finset (Fin (dimension i))) (a : ℕ),
      2*d (atRoot i) ≤ Z.card ∧ 2^a ≤ J.eval i ∧ Reads i Z a (f i)) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i) (f i))) := by
  obtain ⟨ε,hε,h⟩ := pricing d hd hl (queryPoly (NativeFixedBody.budget P)) J
  have he : negligible (fun i ↦ ENNReal.ofReal ((dimension i:ℝ)*ε i)) := by
    simpa only [size_eq] using scaled size hε
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add he he)
  filter_upwards [ha,h,hf] with i hi hi' fi
  obtain ⟨Z,a,hZ,hm,hr⟩ := hi
  have hB := NativeTag.block i Z hZ hm _ hr
  have hx := NativeTag.mean i P hi'.2 hi'.1 _ fi _ _ hB
  have hy := NativeTag.mean i P hi'.2 hi'.1 _ fi _ _ (NativeTag.zero_local i _ _ _ hB)
  exact ENNReal.ofReal_le_ofReal ((NativeHints.actual_le _ _).trans
    ((NativeTag.comparison i _).trans (add_le_add hx hy)))

theorem projected (hl : Hard cubic) (P : Polynomial ℕ) (f : ∀ i, ViewObserver i)
    (hf : Small f P) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i)
        (NativeTag.read i (first i cubic) (fun _ ↦ f i)))) := by
  apply secure cubic fits hl P 1
  · filter_upwards with i
    intro x
    refine ⟨_,project i (first i cubic) x,hf i,?_⟩
    funext A
    simp only [NativeSketch.centered,NativeFixedBody.uniform,NativeTag.read_response]
  filter_upwards [first_card cubic fits] with i hi
  refine ⟨first i cubic,0,hi.ge,by simp,fun _ _ ↦ false,?_⟩
  intro x y he _ A
  rw [NativeTag.read_response,NativeTag.read_response,he]

theorem extra (hd : ∀ i, d i ≤ dimension i) (hl : Hard d)
    (P J : Polynomial ℕ) (a : ℕ → ℕ)
    (ha : ∀ᶠ i in atTop, 2^(a i) ≤ J.eval i)
    (leak : ∀ i, Correction.Affine.Body i → Bits (a i))
    (g : ∀ i, Correction.Affine.Body i → Bits (a i) → ViewObserver i)
    (hg : ∀ᶠ i in atTop, ∀ b t, Mixture (StoredParity.Circuit.wires i) (g i b t) (P.eval i)) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i)
        (disclose i (first i d) (leak i) (g i)))) := by
  apply secure d hd hl P J
  · filter_upwards [hg] with i hi
    intro x
    let z := project i (first i d) x
    refine ⟨_,z,hi z (leak i x),?_⟩
    funext A
    simp only [NativeSketch.centered,NativeFixedBody.uniform,NativeTag.disclose_response,z]
  filter_upwards [ha,first_card d hd] with i hi he
  refine ⟨first i d,a i,he.ge,hi,leak i,?_⟩
  intro x y h h' A
  rw [NativeTag.disclose_response,NativeTag.disclose_response,h,h']

theorem cubic_card : ∀ᶠ i in atTop,
    (first i cubic).card = 2 * (2 * (Nat.sqrt i + 1) + 1)^3 :=
  first_card cubic fits

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeScale
