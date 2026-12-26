import FormalProof4FHE.LWE.GSWOneCircularNativeBandSecurity

/-! # Subtracting the internal products of an independent binary string -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeClique
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)

open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)

open NativeHints (observeBody reserve record restore)
open NativeXor (Fits val bit)
open GSWBinaryRandomization (Monomial monomialValue)
open Parity (combine flipBy)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank levelRow)
open GSWQuadraticPreimageGSW

/-! ## Canceling products inside an independent binary subgraph -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "R" => ZMod (modulus k)
local notation "Ks" => Bits (dimension k)
local notation "Body" => Correction.Affine.Body k

variable (T : Finset (Fin (dimension k)))

local notation "Pos" => Fin (dimension k)
local notation "gwt" => GSWMixedStoredView.weight (native k) N (publicSamples k)
local notation "gshape" => shape (native k) N (publicSamples k)
local notation "Tag" => NativeHints.Label k T

def selected (U : Finset Pos) (t : Ks) (m : Monomial N) : Prop :=
  match m with
  | .quadratic i j => i ≠ j ∧ i ∈ U ∧ j ∈ U ∧ t i = true ∧ t j = true
  | _ => False

noncomputable def correction (U : Finset Pos) (t : Ks) : Body := fun c ↦
  if selected k U t (gshape c) then -(gwt c) else 0

def Flat (U : Finset Pos) (w : Ks) :=
  T ⊆ U ∧ ∀ i ∈ T, ∀ j ∈ T, w i = w j

theorem many (U : Finset Pos) (w : Ks) :
    ∃ J : Finset Pos, U.card ≤ 2*J.card ∧ Flat k J U w := by
  let A := U.filter (fun i ↦ w i = true)
  let B := U.filter (fun i ↦ w i ≠ true)
  have h : A.card+B.card = U.card := Finset.card_filter_add_card_filter_not ..
  by_cases ha : U.card ≤ 2*A.card
  · refine ⟨A,ha,Finset.filter_subset _ _,?_⟩
    intro i hi j hj
    exact (Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm
  refine ⟨B,by omega,Finset.filter_subset _ _,?_⟩
  intro i hi j hj
  exact (Bool.eq_false_iff.mpr (Finset.mem_filter.mp hi).2).trans
    (Bool.eq_false_iff.mpr (Finset.mem_filter.mp hj).2).symm

def same (l : Tag) (s : Ks) := record k T s = l

theorem exterior_bit (l : Tag) (i : Pos) (hi : i ∉ T) {s : Ks} (hs : same k T l s) :
    s i = restore k T l i := by
  unfold same at hs
  rw [← hs,NativeHints.outside k T s hi]

theorem outer (l : Tag) (i j : Pos) (hi : i ∉ T) (x y : Bool) :
    Fits (same k T l) (fun s ↦ (val (s i ^^ x):R) * val (s j ^^ y)) := by
  apply Fits.congr (((bit j).flip y).mul (val (restore k T l i ^^ x):R))
  intro s hs
  rw [exterior_bit k T l i hi hs]

theorem same_flip (l : Tag) (i j : Pos) (x : Bool) :
    Fits (same k T l) (fun s ↦
      (val (s i):R) * val (s j) - val (s i ^^ x) * val (s j ^^ x)) := by
  cases x with
  | false =>
    apply Fits.congr (NativeXor.constant (0:R))
    intro s _
    simp
  | true =>
    apply Fits.congr (((bit i).add (bit j)).sub (NativeXor.constant (1:R)))
    intro s _
    simp only [Bool.xor_true,NativeXor.complement]
    ring

end

/-! ## The translated signal is affine after fixing the exterior bits -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "Ks" => Bits (dimension k)
local notation "Mask" => PlantedMasks.Mask k
local notation "Body" => Correction.Affine.Body k
local notation "pub" => publicSamples k
local notation "Q" => StoredParity.signal (native k) pub

variable (T : Finset (Fin (dimension k)))

local notation "Pos" => Fin (dimension k)
local notation "gwt" => GSWMixedStoredView.weight (native k) N (publicSamples k)
local notation "gshape" => shape (native k) N (publicSamples k)
local notation "Tag" => NativeHints.Label k T

variable (U : Finset (Fin (dimension k))) (w : Bits (dimension k))

theorem exterior (l : Tag) (i j : Pos) (he : ¬(i ∈ T ∧ j ∈ T)) (x y : Bool) :
    Fits (same k T l) (fun s ↦ (val (s i ^^ x):R) * val (s j ^^ y)) := by
  by_cases h : i ∈ T
  · have hj : j ∉ T := fun hj ↦ he ⟨h,hj⟩
    exact (outer k T l j i hj y x).congr fun _ _ ↦ mul_comm _ _
  exact outer k T l i j h x y

theorem quadratic (h : Flat k T U w) (l : Tag) (i j : Pos) (a : R) :
    Fits (same k T l) (fun s ↦ a * ((val (s i):R) * val (s j)) +
      if selected k U (combine s w) (.quadratic i j) then -a else 0) := by
  by_cases he : i = j
  · subst j
    apply Fits.congr ((bit i).mul a)
    intro s _
    cases s i <;> simp [selected,val]
  by_cases hu : i ∈ U ∧ j ∈ U
  · have hd : Fits (same k T l) (fun s ↦
        (val (s i):R) * val (s j) - val (s i ^^ w i) * val (s j ^^ w j)) := by
      by_cases ht : i ∈ T ∧ j ∈ T
      · rw [h.2 i ht.1 j ht.2]
        exact same_flip k T l i j (w j)
      have hf : Fits (same k T l) (fun s ↦ (val (s i):R) * val (s j)) := by
        simpa only [Bool.xor_false] using exterior k T l i j ht false false
      exact hf.sub (exterior k T l i j ht (w i) (w j))
    apply Fits.congr (hd.mul a)
    intro s _
    have hf : (if selected k U (combine s w) (.quadratic i j) then -a else 0) =
        -(a * (val (s i ^^ w i) * val (s j ^^ w j))) := by
      simp only [selected,Parity.combine,hu.1,hu.2,val]
      cases (s i ^^ w i) <;> cases (s j ^^ w j) <;> simp [he]
    rw [hf]
    ring
  have ht : ¬(i ∈ T ∧ j ∈ T) := fun hx ↦ hu ⟨h.1 hx.1,h.1 hx.2⟩
  apply Fits.congr ((exterior k T l i j ht false false).mul a)
  intro s _
  have hn : ¬ selected k U (combine s w) (.quadratic i j) :=
    fun ha ↦ hu ⟨ha.2.1,ha.2.2.1⟩
  simp only [hn,ite_false,Bool.xor_false,add_zero]

theorem term (h : Flat k T U w) (l : Tag) (m : Monomial N) (a : R) :
    Fits (same k T l) (fun s ↦ a * monomialValue m (binaryEmbed s) +
      if selected k U (combine s w) m then -a else 0) := by
  cases m with
  | zero =>
    simpa [selected,monomialValue] using
      (NativeXor.constant (P := same k T l) (a*0))
  | linear i =>
    apply Fits.congr ((bit i).mul a)
    intro s _
    simp [selected,monomialValue,val,binaryEmbed]
  | quadratic i j => exact quadratic k T U w h l i j a

theorem affine (h : Flat k T U w) :
    ∃ (A : Tag → Mask) (v : Tag → Body), ∀ s : Ks,
      Q s + correction k U (combine s w) =
        binaryEmbed s ᵥ* A (record k T s) + v (record k T s) := by
  choose a t ha using (fun (l : Tag) (c : Fin M) ↦
    show ∃ (u : Fin N → R) (v : R), ∀ s : Ks, same k T l s →
      Q s c + correction k U (combine s w) c = binaryEmbed s ⬝ᵥ u + v from
        term k T U w h l (gshape c) (gwt c))
  refine ⟨fun l ↦ Matrix.of (fun i c ↦ a l c i),t,?_⟩
  intro s
  funext c
  exact ha (record k T s) c s rfl

end

/-! ## Pseudorandomness after subtracting the products of an independent binary string -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "pub" => publicSamples k
local notation "Q" => StoredParity.signal (native k) pub

variable (T : Finset (Fin (dimension k)))

local notation "idealView" => GSWOneCircular.ideal (native k) N pub

variable (U : Finset (Fin (dimension k))) (w : Bits (dimension k))

noncomputable def error (f : ViewObserver k) (s t : Ks) :=
  |observeBody k f s (Q s + correction k U t) - score idealView f|

theorem uniform (hl : Hard dimension) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (U : Finset (Fin (dimension i))) (b : ℕ),
        2 * (reserve i + b) ≤ U.card →
        ∀ (L : Type) [Fintype L], Fintype.card L ≤ 2^b →
        ∀ (a : Bits (dimension i) → L) (f : L → ViewObserver i),
          (∀ l, Mixture (StoredParity.Circuit.wires i) (f l) (P.eval i)) →
          ∀ w, (𝔼 s, error i U (f (a s)) s (Parity.combine s w)) ≤ ε i := by
  obtain ⟨ε,hε,ht⟩ := NativeHints.stored_bound hl P
  refine ⟨ε,hε,?_⟩
  filter_upwards [ht] with i hi
  intro V b hv L inst hc a f hf m
  obtain ⟨J,hJ,hm⟩ := many i V m
  obtain ⟨A,v,hA⟩ := affine i J V m hm
  have hs := NativeHints.extra_fit i J (b := b) (l := 0) (by omega) L hc
  simp only [pow_zero,one_mul] at hs
  have h := hi _ hs (fun s ↦ (record i J s,a s)) (fun z ↦ (-A z.1,v z.1))
    (fun z ↦ f z.2) (fun _ ↦ hf _)
  simpa only [error,hA,NativeHints.translate_body] using h

theorem independent (hl : Hard dimension) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (U : Finset (Fin (dimension i))) (b : ℕ),
        2 * (reserve i + b) ≤ U.card →
        ∀ (L : Type) [Fintype L], Fintype.card L ≤ 2^b →
        ∀ (a : Bits (dimension i) → Bits (dimension i) → L) (f : L → ViewObserver i),
          (∀ l, Mixture (StoredParity.Circuit.wires i) (f l) (P.eval i)) →
          (𝔼 t, 𝔼 s, error i U (f (a s t)) s t) ≤ ε i := by
  obtain ⟨ε,hε,ht⟩ := uniform hl P
  refine ⟨ε,hε,?_⟩
  filter_upwards [ht] with i hi
  intro V b hv L inst hc a f hf
  have hm (m : Bits (dimension i)) (_ : m ∈ Finset.univ) :=
    hi V b hv L hc (fun s ↦ a s (Parity.combine s m)) f hf m
  have he := Finset.expect_le Finset.univ_nonempty hm
  rw [Finset.expect_comm] at he
  rw [Finset.expect_comm]
  refine le_trans ?_ he
  refine Finset.expect_le_expect fun s _ ↦ le_of_eq ?_
  symm
  exact Fintype.expect_equiv (flipBy s) _ _ (fun _ ↦ rfl)

noncomputable def average (f : ViewObserver k) := 𝔼 t, 𝔼 s, error k U f s t

theorem security (hl : Hard dimension) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (U : Finset (Fin (dimension i))), 2 * reserve i ≤ U.card →
        ∀ (f : ViewObserver i), Mixture (StoredParity.Circuit.wires i) f (P.eval i) →
          average i U f ≤ ε i := by
  obtain ⟨ε,hε,ht⟩ := independent hl P
  refine ⟨ε,hε,?_⟩
  filter_upwards [ht] with i hi
  intro V hv f hf
  exact hi V 0 (by simpa using hv) Unit (by simp) (fun _ _ ↦ ()) (fun _ ↦ f) (fun _ ↦ hf)

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeClique
