import FormalProof4FHE.LWE.GSWOneCircularLocalLevelsComparison

/-! # Increasingly many complete levels and few omitted raw response bits -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.LocalLevels
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)

open StoredParity.Circuit.Correction
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open NativeBias (iid_average uniform_average)
open NativeShort (price project mat)
open HelperEntropy (exchange)
open NativeExtend (medium)
open NativeSpread (fixed uniform start risk branch output simulate shifted embed SmallCost)
open NativeResize (widen merge discrepancy)
open TFHE.NoiseBounds
open HelperEntropy (padding modulus_split high)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix
  (atRoot smaller square_bound poly_mono index_negligible)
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
open LocalInterval (Partition block expand AffineOn Priced)
open ParityGrid (Place Layout encode model turn belongs)
open NativeParity (offset)
open IntervalDepth (observe)
open NativeHints (address address_pair address_body address_public)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow)
open IntervalBits (high low band)

/-! ## Simultaneous growth of the table order and reduction depth -/

section

open scoped Topology
open Switch.Slice.Separate.Cube.Adaptive.Threshold.Edges.Flux.Hadamard.Tagged.Reindexed
open Mixed.Erase.Packing.Random.Grid.Sweep.Growing (schedule)

def Paid (j a : ℕ → ℕ) :=
  ∀ P : Polynomial ℕ, ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
    ∀ᶠ i in atTop, Priced i (j i) (a i) P (ε i)

structure Valid (j a : ℕ → ℕ) : Prop where
  grows : Tendsto j atTop atTop
  fits : ∀ᶠ i in atTop, j i ≤ i
  small : ∀ b : ℕ, ∀ᶠ i in atTop, (2 * dimension (j i))^b ≤ i
  paid : Paid j a

theorem growing (hl : Hard dimension) :
    ∃ j a : ℕ → ℕ, Monotone a ∧ Tendsto a atTop atTop ∧ Valid j a := by
  let _ : Countable (Polynomial ℕ) :=
    (show Countable (AddMonoidAlgebra ℕ ℕ) from AddMonoidAlgebra.coeff_injective.countable)
  choose ε he hs using fun c ↦ LocalInterval.price_at (5*c+1) c hl
  let J := fun c ↦ idx (5*c+1)
  let Q := fun (x : Polynomial ℕ × ℕ) (c i : ℕ) ↦
    c ≤ J c i ∧ J c i ≤ i ∧ (2 * dimension (J c i))^c ≤ i ∧
    Priced i (J c i) c x.1 (ε c x.1 i) ∧
    (i:ℝ)^x.2 * max (ε c x.1 i) 0 ≤ 1 / ((i:ℝ)+1)
  have hQ (x c) : ∀ᶠ i in atTop, Q x c i := by
    have hx : 5*c < 2^(5*c+1) := (Nat.lt_succ_self _).trans Nat.lt_two_pow_self
    exact ((IntervalDepth.tends _).eventually (eventually_ge_atTop c)).and
      ((below _).and ((IntervalDepth.few _ _ hx).and ((hs c x.1).and
        (IntervalDepth.uniform_rate (he c x.1) x.2))))
  obtain ⟨a,hm,ht,h⟩ := schedule Q hQ
  let j := fun i ↦ J (a i) i
  have h₀ : ∀ᶠ i in atTop, a i ≤ j i ∧ j i ≤ i ∧ (2 * dimension (j i))^(a i) ≤ i := by
    filter_upwards [h (0,0)] with i hi
    have hu := hi _ le_rfl
    exact ⟨hu.1,hu.2.1,hu.2.2.1⟩
  refine ⟨j,a,hm,ht,tendsto_atTop_mono' _ (h₀.mono fun _ hi ↦ hi.1) ht,
    h₀.mono fun _ hi ↦ hi.2.1,?_,?_⟩
  · intro b
    filter_upwards [h₀,ht.eventually (eventually_ge_atTop b)] with i hi hb
    have hd : 0 < 2 * dimension (j i) := by rw [Correction.Worst.Padding.dim_formula]; positivity
    exact (Nat.pow_le_pow_right hd hb).trans hi.2.2
  intro P
  refine ⟨fun i ↦ ε (a i) P i,?_,?_⟩
  · suffices hn : negligible (fun i ↦ ENNReal.ofReal (max (ε (a i) P i) 0)) by simpa using hn
    rw [negligible_ofReal_iff (fun i ↦ le_max_right _ _)]
    intro b
    have hu : Tendsto (fun i : ℕ ↦ 1 / ((i:ℝ)+1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_mono
        (fun i : ℕ ↦ show (i:ℝ) ≤ i + 1 by linarith) tendsto_natCast_atTop_atTop)
    refine squeeze_zero' (Eventually.of_forall fun i ↦ mul_nonneg (by positivity)
      (le_max_right _ _)) ?_ hu
    filter_upwards [h (P,b)] with i hi
    exact (hi _ le_rfl).2.2.2.2
  filter_upwards [h (P,0)] with i hi
  exact (hi _ le_rfl).2.2.2.1

end

/-! ## Keeping complete top levels and every response outside a small block -/

section

open scoped Topology
open Switch.Slice.Separate.Cube.Adaptive.Threshold.Edges.Flux.Hadamard.Tagged.Reindexed
open Mixed.Erase.Packing.Random.Grid.Sweep.Growing (schedule)

local notation "Adv" k:arg d:arg =>
  advantage (native k) (dimension k) (publicSamples k) (IntervalCover.noise k) d

def Uses (j a : ℕ → ℕ) (f : ∀ i, ViewObserver i) :=
  ∀ᶠ i in atTop, ∃ e : Partition i (j i), Reads i (block i e) (a i) (f i)

theorem exists_block {i j : ℕ} (h : j ≤ i) : Nonempty (Partition i j) := by
  have hd : dimension j ≤ dimension i := by simpa only [size_eq] using poly_mono size h
  exact ⟨Fintype.equivOfCardEq (by
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin,Nat.add_sub_of_le hd])⟩

theorem available {j a : ℕ → ℕ} (h : Valid j a) :
    ∀ᶠ i in atTop, Nonempty (Partition i (j i)) :=
  h.fits.mono fun _ hi ↦ exists_block hi

theorem comparison {j a : ℕ → ℕ} (h : Paid j a) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (e : Partition i (j i)) (ι : Place (j i) (a i)) (f : ViewObserver i),
        Mixture (StoredParity.Circuit.wires i) f (P.eval i) →
          |Adv i f - gap i e ι f| ≤ ε i := by
  obtain ⟨ε,hε,hp⟩ := h P
  refine ⟨_,negligible_ofReal_add IntervalBits.loss_small hε,?_⟩
  filter_upwards [hp,eventually_ge_atTop 2] with i hi hk
  exact fun e ι f hf ↦ finite i e ι hk hi f hf

theorem security {j a : ℕ → ℕ} (h : Paid j a) (P : Polynomial ℕ)
    (f : ∀ i, ViewObserver i) (hf : Small f P) (hr : Uses j a f) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (f i))) := by
  obtain ⟨ε,hε,ht⟩ := comparison h P
  refine negligible_of_eventuallyLE ?_ hε
  filter_upwards [ht,hr,active_bound] with i hi hu hk
  obtain ⟨e,he⟩ := hu
  have hh := hi e (ParityGrid.place (j i) (a i)) _ (hf i)
  rw [vanish _ _ _ hk _ he,sub_zero] at hh
  exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans hh)

theorem explicit (hl : Hard dimension) (b a : ℕ) (P : Polynomial ℕ)
    (f : ∀ i, ViewObserver i) (hf : Small f P) (hr : Uses (idx b) (fun _ ↦ a) f) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (f i))) :=
  security (j := idx b) (a := fun _ ↦ a) (LocalInterval.price_at b a hl) P f hf hr

theorem combined (hl : Hard dimension) :
    Operational.Reusable IntervalCover.noise ∧ Operational.Through IntervalCover.noise 14 ∧
    ∃ j a : ℕ → ℕ, Monotone a ∧ Tendsto a atTop atTop ∧ Valid j a ∧
      ∀ (P : Polynomial ℕ) (f : ∀ i, ViewObserver i), Small f P → Uses j a f →
        negligible (fun i ↦ ENNReal.ofReal (Adv i (f i))) := by
  obtain ⟨hc,hg⟩ := Operational.interval_family hl
  obtain ⟨j,a,hm,ht,h⟩ := growing hl
  exact ⟨hc,hg,j,a,hm,ht,h,security h.paid⟩

end

/-! ## Counting the exceptional raw bits of the responses -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Y" => Correction.Affine.Body k
local notation "Mask" => PlantedMasks.Mask k
local notation "O" => ViewObserver k
local notation "SetK" => Finset (Fin (dimension k))
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)

local notation "Pos" => Fin (dimension k)
local notation "Col" => Fin (count k)
local notation "W" => width k

open IntervalBits (bitAt)

/-- Actual response bits whose values are allowed to change. -/
noncomputable def omitted (H : SetK) (a : ℕ) : Finset (Col × Fin W) :=
  Finset.univ.filter fun x ↦ Affected k H a x.1 x.2.val

theorem count_bits (H : SetK) (a : ℕ) :
    (omitted k H a).card ≤ (H.card * band k)^2 := by
  let D := IntervalBits.top k (band k)
  let E := H ×ˢ (H ×ˢ (D ×ˢ D))
  let F : Pos × Pos × Fin W × Fin W → Col × Fin W :=
    fun p ↦ (levelRow k (p.1,p.2.1.succ) p.2.2.1,p.2.2.2)
  have he : omitted k H a ⊆ E.image F := by
    rintro ⟨c,t⟩ ht
    obtain ⟨i,u,d,⟨hi,hu,_,hd⟩,hc,hl⟩ := (Finset.mem_filter.mp ht).2
    refine Finset.mem_image.mpr ⟨⟨i,u,d,t⟩,?_,Prod.ext hc.symm rfl⟩
    have hm : t ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hd.trans
      (((Nat.le_add_right _ _).trans (Nat.le_succ _)).trans hl)⟩
    have hm' : (d : Fin W) ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hd⟩
    exact Finset.mem_product.mpr ⟨hi,Finset.mem_product.mpr ⟨hu,Finset.mem_product.mpr ⟨hm',hm⟩⟩⟩
  refine (Finset.card_le_card he).trans (Finset.card_image_le.trans ?_)
  simp only [E,D,Finset.card_product]
  have hd := IntervalBits.top_card k (band k)
  refine (Nat.mul_le_mul_left H.card (Nat.mul_le_mul_left H.card
    (Nat.mul_le_mul hd hd))).trans_eq ?_
  ring

theorem bit_eq {H : SetK} {a : ℕ} {b c : Y} (h : Agrees k H a b c) (u : Col) (t : Fin W)
    (ht : (u,t) ∉ omitted k H a) : bitAt k (b u) t.val = bitAt k (c u) t.val := by
  by_cases hu : Internal k H u
  · obtain ⟨i,j,d,hd,rfl⟩ := hu
    have hl : t.val < d.val+a+1 := by
      by_contra! hn
      exact ht (Finset.mem_filter.mpr ⟨Finset.mem_univ _,i,j,d,hd,rfl,hn⟩)
    have he := congrArg (fun v : ℕ ↦ v.testBit t.val) (h.2 i j d hd).1
    simpa only [bitAt,Nat.testBit_mod_two_pow,decide_eq_true hl,Bool.true_and] using he
  rw [h.1 u hu]

def Raw (H : SetK) (a : ℕ) (f : O) :=
  ∀ (A : Mask) (b c : Y), (∀ u t, (u,t) ∉ omitted k H a →
    bitAt k (b u) t.val = bitAt k (c u) t.val) → f (save (A,b)) = f (save (A,c))

theorem raw_reads {H : SetK} {a : ℕ} {f : O} (hr : Raw k H a f) : Reads k H a f :=
  fun A b c he ↦ hr A b c (bit_eq k he)

end

section

open scoped Topology
open Switch.Slice.Separate.Cube.Adaptive.Threshold.Edges.Flux.Hadamard.Tagged.Reindexed
open Mixed.Erase.Packing.Random.Grid.Sweep.Growing (schedule)

local notation "Adv" k:arg d:arg =>
  advantage (native k) (dimension k) (publicSamples k) (IntervalCover.noise k) d

theorem subpoly {j a : ℕ → ℕ} (h : Valid j a) (b : ℕ) :
    ∀ᶠ i in atTop, ∀ (e : Partition i (j i)),
      (omitted i (block i e) (a i)).card ^ b ≤ i := by
  filter_upwards [h.small (4*b),IntervalBits.band_small (4*b)] with i hi hb
  intro e
  refine (Nat.pow_le_pow_left (count_bits i (block i e) (a i)) _).trans ?_
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  rw [LocalInterval.block_card,← pow_mul,← pow_mul,mul_pow,show 2*(b*2) = 4*b by ring,sq i]
  exact Nat.mul_le_mul ((Nat.pow_le_pow_left
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)) _).trans hi) hb

theorem raw_family (hl : Hard dimension) :
    ∃ j a : ℕ → ℕ, Monotone a ∧ Tendsto a atTop atTop ∧ Valid j a ∧
      (∀ b : ℕ, ∀ᶠ i in atTop, ∀ (e : Partition i (j i)),
        (omitted i (block i e) (a i)).card ^ b ≤ i) ∧
      ∀ (P : Polynomial ℕ) (f : ∀ i, ViewObserver i), Small f P →
        (∀ᶠ i in atTop, ∃ e : Partition i (j i), Raw i (block i e) (a i) (f i)) →
          negligible (fun i ↦ ENNReal.ofReal (Adv i (f i))) := by
  obtain ⟨j,a,hm,ht,h⟩ := growing hl
  refine ⟨j,a,hm,ht,h,subpoly h,?_⟩
  intro P f hf hr
  apply security h.paid P f hf
  filter_upwards [hr] with i hi
  obtain ⟨e,he⟩ := hi
  exact ⟨e,raw_reads i he⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.LocalLevels
