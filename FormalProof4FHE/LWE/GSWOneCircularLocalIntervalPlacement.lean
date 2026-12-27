import FormalProof4FHE.LWE.GSWOneCircularLocalIntervalBounded

/-! # Padding a class of translated parities back to the complete stored key -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.LocalInterval
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)

open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open NativeBias (iid_average uniform_average)
open NativeShort (price project mat)
open HelperEntropy (exchange)
open Amplify (swapE pure_flag)
open NativeExtend (medium)
open NativeSpread (fixed uniform start risk branch output simulate shifted embed SmallCost)
open NativeResize (widen merge discrepancy)
open TFHE.NoiseBounds
open HelperEntropy (padding modulus_split high)
open Mini.Remix (atRoot smaller square_bound poly_mono index_negligible)
open Tangent.Clique.Direct.Flip.Original (size size_eq)

open IntervalDepth (idx below keep budget budget_le split_modulus)
open IntervalCover (radiusAt)
open NativeLift (work cap cap_small mean_charge)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open IntervalCover (noise)
open Restriction (join masks Masks joined)
open IntervalLift (first second toll fee)

/-! ## Restoring the fixed secret coordinates and every public row -/

section

variable (t k : ℕ) {n d : ℕ}
local notation "N" => dimension k
local notation "K" => Bits n
local notation "idealView" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "wire" => StoredParity.Circuit.wires k

local notation "Y" => Correction.Affine.Body k
local notation "Mask" => PlantedMasks.Mask k
local notation "adj" => IntervalDepth.observe k (IntervalCover.noise k)

variable (e : Fin n ⊕ Fin (dimension k - n) ≃ Fin (dimension k))
local notation "Side" => Bits (dimension k - n)
local notation "Gates" P:arg => Polynomial.eval k (queryPoly (queryPoly P))
local notation "newKey" => Restriction.join e Bool

theorem stored (P : Polynomial ℕ) {ε : ℝ} (h : Affordable k d (Gates P) ε)
    (hn : n ≤ N) (hd : NativeShort.factor n d ≤ Real.exp 1944)
    {I : Type} [Fintype I] [Nonempty I] (X : I → K) (hx : price X d ≤ Real.exp 2)
    (b : Side) (f : ViewObserver k) (hf : Mixture wire f (P.eval k)) (A : Mask) (v : Y) :
    (𝔼 i, |adj f (newKey (X i,b)) (binaryEmbed (newKey (X i,b)) ᵥ* A + v) -
       score idealView f|) ≤ ε := by
  let F := NativeResize.query k f (-A,v)
  have hu := NativeResize.query_gate k f P hf (-A,v)
  have hb := NativeBlock.pad_gate k e b F (queryPoly P) hu
  refine le_trans (le_of_eq ?_) (h n hn hd I X hx _ hb)
  refine Finset.expect_congr rfl fun i _ ↦ congrArg abs ?_
  rw [← NativeBlock.pad_real,← NativeBlock.pad_fair]
  unfold F
  rw [IntervalDepth.translate,NativeResize.query_fair]

theorem compare (P : Polynomial ℕ) {ε : ℝ} (h : Affordable k d (Gates P) ε)
    (hn : n ≤ N) (hd : NativeShort.factor n d ≤ Real.exp 1944)
    {I : Type} [Fintype I] [Nonempty I] (X : I → K) (hx : price X d ≤ Real.exp 2)
    (b : Side) (f : ViewObserver k) (hf : Mixture wire f (P.eval k)) (A : Mask) (v : Y) :
    (𝔼 i, |adj f (newKey (X i,b)) (binaryEmbed (newKey (X i,b)) ᵥ* A + v) -
       adj f (newKey (X i,b)) 0|) ≤ ε + ε := by
  have hz := stored k e P h hn hd X hx b f hf 0 0
  simp only [vecMul_zero,add_zero] at hz
  refine le_trans ?_ (add_le_add (stored k e P h hn hd X hx b f hf A v) hz)
  rw [← Finset.expect_add_distrib]
  exact Finset.expect_le_expect fun i _ ↦
    (abs_sub_le _ _ _).trans (add_le_add le_rfl (abs_sub_comm _ _).le)

end

/-! ## Embedding a parity table in an arbitrary block -/

section

open ParityGrid (Layout code encode belongs)

section

variable (t k : ℕ) {n d : ℕ}
local notation "N" => dimension k
local notation "K" => Bits n
local notation "wire" => StoredParity.Circuit.wires k

local notation "Full" => Bits (dimension k)
local notation "Y" => Correction.Affine.Body k
local notation "Mask" => PlantedMasks.Mask k
local notation "adj" => IntervalDepth.observe k (IntervalCover.noise k)

variable (e : Fin n ⊕ Fin (dimension k - n) ≃ Fin (dimension k))
local notation "Side" => Bits (dimension k - n)
local notation "Gates" P:arg => Polynomial.eval k (queryPoly (queryPoly P))
local notation "newKey" => Restriction.join e Bool

variable {a : ℕ} (ι : ParityGrid.Layout n d (a+2))

def left : Fin n ↪ Fin N := Function.Embedding.inl.trans e.toEmbedding

def block := Finset.univ.map (left k e)

theorem block_card : (block k e).card = n := by simp [block]

def expand := ι.trans (left k e)

def inside (l : Full) : K := fun i ↦ l (left k e i)

def suffix (l : Full) : Side := fun i ↦ l (e (.inr i))

theorem at_left (x : Bits d) (i : Fin n) :
    code (expand k e ι) x (left k e i) = code ι x i := by
  by_cases h : i ∈ Set.range ι
  · obtain ⟨p,rfl⟩ := h
    change code (expand k e ι) x (expand k e ι p) = _
    rw [ParityGrid.at_slot,ParityGrid.at_slot]
  rw [ParityGrid.outside _ x i h]
  refine ParityGrid.outside _ _ _ ?_
  rintro ⟨p,hp⟩
  exact h ⟨p,(left k e).injective hp⟩

theorem untouched (x : Bits d) (i : Fin N) (hi : i ∉ block k e) :
    code (expand k e ι) x i = false := by
  refine ParityGrid.outside _ _ _ ?_
  rintro ⟨p,rfl⟩
  exact hi (Finset.mem_map.mpr ⟨ι p,Finset.mem_univ _,rfl⟩)

theorem fixed_record (l s : Full) (h : belongs (expand k e ι) l s) :
    NativeHints.record k (block k e) s = NativeHints.record k (block k e) l := by
  obtain ⟨x,rfl⟩ := h
  funext j
  have hj : j.val ∉ block k e := Finset.mem_compl.mp j.property
  simp [NativeHints.record,encode,Parity.combine,untouched k e ι x j.val hj]

theorem representation (l : Full) (x : Bits d) :
    encode (expand k e ι) l x = newKey (encode ι (inside k e l) x,suffix k e l) := by
  funext i
  obtain ⟨u,rfl⟩ := e.surjective i
  simp only [Restriction.join,Equiv.coe_fn_mk,Equiv.symm_apply_apply]
  cases u with
  | inl j =>
    change encode (expand k e ι) l x (left k e j) = encode ι (inside k e l) x j
    simp only [encode,Parity.combine,at_left,inside]
  | inr j =>
    have hj : e (.inr j) ∉ block k e := by
      intro h
      obtain ⟨p,_,hp⟩ := Finset.mem_map.mp h
      exact Sum.inl_ne_inr (e.injective hp)
    change encode (expand k e ι) l x (e (.inr j)) = suffix k e l j
    simp [encode,Parity.combine,untouched k e ι x _ hj,suffix]

/-- The response is affine separately for each translated parity table. -/
def AffineOn (G : Full → Full → Y) :=
  ∀ l : Full, ∃ (A : Mask) (v : Y), ∀ s, belongs (expand k e ι) l s →
    G l s = binaryEmbed s ᵥ* A + v

theorem affine (P : Polynomial ℕ) {u : ℕ} {ε : ℝ} (h : Affordable k u (Gates P) ε)
    (hn : n ≤ N) (hd : NativeShort.factor n u ≤ Real.exp 1944)
    (hc : ∀ l, price (encode ι l) u ≤ Real.exp 2)
    {G : Full → Full → Y} (hg : AffineOn k e ι G)
    (f : ViewObserver k) (hf : Mixture wire f (P.eval k)) :
    (𝔼 l, 𝔼 x, |adj f (encode (expand k e ι) l x) (G l (encode (expand k e ι) l x)) -
       adj f (encode (expand k e ι) l x) 0|) ≤ ε + ε := by
  refine Finset.expect_le Finset.univ_nonempty fun l _ ↦ ?_
  obtain ⟨A,v,hv⟩ := hg l
  refine le_trans (le_of_eq ?_) (compare k e P h hn hd _ (hc (inside k e l))
    (suffix k e l) f hf A v)
  refine Finset.expect_congr rfl fun x _ ↦ ?_
  rw [hv _ ⟨x,rfl⟩,representation]

end

end

/-! ## Independently choosing the block size and the parity order -/

section

variable (t k : ℕ) {n d : ℕ}
local notation "wire" => StoredParity.Circuit.wires k

local notation "Full" => Bits (dimension k)
local notation "Y" => Correction.Affine.Body k
local notation "adj" => IntervalDepth.observe k (IntervalCover.noise k)

open ParityGrid (Place encode)
open IntervalGrid (depth)

abbrev Partition (k j : ℕ) :=
  Fin (dimension j) ⊕ Fin (dimension k - dimension j) ≃ Fin (dimension k)

def Priced (j a : ℕ) (P : Polynomial ℕ) (ε : ℝ) : Prop :=
  ∀ (e : Partition k j) (ι : Place j a) (G : Full → Full → Y),
    AffineOn k e ι G →
      ∀ f : ViewObserver k, Mixture wire f (P.eval k) →
        (𝔼 l, 𝔼 x, |adj f (encode (expand k e ι) l x) (G l (encode (expand k e ι) l x)) -
          adj f (encode (expand k e ι) l x) 0|) ≤ ε

theorem index_add (t b k : ℕ) : idx (t+b) k = idx t (idx b k) := by
  induction b generalizing k with
  | zero => rfl
  | succ b ih => rw [← Nat.add_assoc,idx,ih]; rfl

theorem price_at (b a : ℕ) (hl : Hard dimension) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, Priced i (idx b i) a P (ε i) := by
  let p := depth (a+2)
  obtain ⟨ε,hε,h⟩ := small (p+b) hl (queryPoly (queryPoly P))
  refine ⟨_,negligible_ofReal_add hε hε,?_⟩
  have hb := IntervalDepth.tends b
  filter_upwards [h,below b,hb.eventually (IntervalGrid.room (show a+2 ≠ 0 by omega)),
    hb.eventually (IntervalLift.below_root p),hb.eventually (eventually_ge_atTop 9)] with
      i hi hk hr ht h₉
  rw [show p+b+1 = p+1+b by omega,index_add] at hi
  intro e ι G hg f hf
  have hn : dimension (idx b i) ≤ dimension i := by
    simpa only [size_eq] using poly_mono size hk
  have hd := NativeShort.factor_le _ h₉ (IntervalLift.dim_le p _ ht)
  exact affine i e ι P hi hn hd
    (fun l ↦ ParityGrid.cost (ParityGrid.covered _ (by omega)) (by omega) hr ι l) hg f hf

end

end FormalProof4FHE.LWE.GSWOneCircular.LocalInterval
