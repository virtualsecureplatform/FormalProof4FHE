import FormalProof4FHE.LWE.GSWOneCircularActiveShiftAffine

/-! # Reports with enough active unread positions -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ActiveShift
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
open Mini.Remix (atRoot smaller)
open NativeBias (uniform_average iid_average)
open LeftoverHash (binarySubsetSum)
open TFHE.NoiseBounds
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)

open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary

open NativePublic (run)
open NativeParity (accept)
open Tangent.Clique.Direct
open NativeShift (shifted shifted_gates shift_ideal)
open MaskCoins (stamp phase signal assign assign_at assign_out coins coins_at)
open StoredParity.Circuit (Circular)
open NativeMoment (Free size_free positions positions_mem vary unchanged abs_power free_card
  Covers integrate_sign image_covers reserve order valid)
open ShiftReports (vote)
open ZeroLeaves (Supported)
open MaskCoins (read draw reader correction)
open NativeWord (ones)

/-! ## Select a subcube among the active unread positions -/

section

variable {n l h u : ℕ}
local notation "Loc" => Fin l ↪ Fin n
local notation "Marks" => Bits l
local notation "Report" => Fin h ↪ Fin l
local notation "Key" => Bits n

def Good (u : ℕ) (y : Marks) (e : Report) := u ≤ (ones (y ∘ e)).card

def Within (L : Loc) (y : Marks) (e : Report) (s t : Key) :=
  (∀ i ∉ Set.range ((active y).trans L), s i = t i) ∧
    ∃ v, coins L y t = assign e (coins L y s) v

theorem subset (L : Loc) (y : Marks) (e : Report) (hu : u ≤ n) :
    ∃ S : Free n u, Good u y e →
      ∀ s t, (∀ i ∉ S.val, t i = s i) → Within L y e s t := by
  by_cases he : Good u y e
  · obtain ⟨a,ha⟩ := NativeWord.select (y ∘ e) he
    let f := (a.trans e).trans L
    let R := Finset.univ.map f
    have hc : R.card = u := by simp [R]
    refine ⟨⟨R,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hc⟩⟩,fun _ s t ht ↦ ?_⟩
    constructor
    · intro i hi
      refine (ht i ?_).symm
      intro hr
      obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hr
      obtain ⟨m,hm⟩ := included (y := y) (i := e (a j)) (ha j)
      exact hi ⟨m,congrArg L hm⟩
    refine ⟨coins L y t ∘ e,?_⟩
    funext i
    by_cases hi : i ∈ Set.range e
    · obtain ⟨j,rfl⟩ := hi
      rw [assign_at]
      rfl
    have hm : L i ∉ R := by
      intro hr
      obtain ⟨j,_,hj⟩ := Finset.mem_map.mp hr
      exact hi ⟨a j,L.injective hj⟩
    rw [assign_out _ _ _ _ hi,coins_at,ht _ hm,coins_at]
  obtain ⟨R,hR,hr⟩ := Finset.exists_subset_card_eq
    (show u ≤ (Finset.univ : Finset (Fin n)).card by simpa using hu)
  exact ⟨⟨R,Finset.mem_powersetCard.mpr ⟨hR,hr⟩⟩,fun h ↦ False.elim (he h)⟩

theorem support (L : Loc) (y : Marks) (hu : u ≤ n) (E : Key → Report) (J : Key → ℝ)
    (hb : ∀ s, |J s| ≤ 1) (hg : ∀ s, J s ≠ 0 → Good u y (E s))
    (hr : ∀ s t, Within L y (E s) s t → E t = E s ∧ J t = J s) : Supported u J := by
  choose S hS using fun e : Report ↦ subset L y e hu
  refine ⟨hb,fun s ↦ S (E s),?_⟩
  intro s hs t ht
  obtain ⟨he,hj⟩ := hr s t (hS (E s) (hg s hs) _ _ ht)
  exact ⟨congrArg S he,hj⟩

end

/-! ## Missing too many of the marked positions in the independent trial -/

section

variable {n l h u : ℕ}
local notation "Loc" => Fin l ↪ Fin n
local notation "Marks" => Bits l
local notation "Report" => Fin h ↪ Fin l

theorem uniform (e : Report) (F : Bits h → ℝ) : (𝔼 y, F (y ∘ e)) = 𝔼 x, F x := by
  rw [← MaskCoins.assign_uniform e (fun y ↦ F (y ∘ e))]
  have he (s : Marks) (x : Bits h) : assign e s x ∘ e = x :=
    funext fun _ ↦ assign_at _ _ _ _
  simp only [he,Finset.expect_const Finset.univ_nonempty]

theorem miss {k : ℕ} (hh : 3*(u+k) ≤ h) (e : Report) :
    (𝔼 y : Marks, if Good u y e then (0 : ℝ) else 1) ≤ (1/2:ℝ)^k := by
  have ha := uniform e (NativeWord.penalty u)
  refine le_trans (Finset.expect_le_expect ?_) (ha.le.trans (NativeWord.penalty_le hh))
  intro y _
  split
  · unfold NativeWord.penalty
    positivity
  next he => exact NativeWord.penalty_large _ (le_of_not_ge he)

/-- At a fixed secret the vector of shifts is a translated fair vector.
A report chosen from the latter can depend on the supplied vector. -/
theorem miss_coins {k : ℕ} (L : Loc) (hh : 3*(u+k) ≤ h)
    (E : Marks → Report) :
    (𝔼 y, 𝔼 s, if Good u y (E (coins L y s)) then (0 : ℝ) else 1) ≤ (1/2:ℝ)^k := by
  have he (y : Marks) :
      (𝔼 s, if Good u y (E (coins L y s)) then (0 : ℝ) else 1) =
        𝔼 w, if Good u y (E w) then (0 : ℝ) else 1 := by
    let F := fun w ↦ if Good u y (E w) then (0 : ℝ) else 1
    refine (uniform L (fun w ↦ F (Parity.combine w y))).trans ?_
    exact Fintype.expect_equiv (Parity.flipBy y) _ F (fun w ↦ by
      have he : Parity.combine w y = Parity.flipBy y w := by
        funext i
        exact Bool.xor_comm _ _
      exact congrArg F he)
  simp only [he]
  rw [Finset.expect_comm]
  exact Finset.expect_le Finset.univ_nonempty fun w _ ↦ miss hh (E w)

end

/-! ## Only successful reports need free positions -/

section

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe_mark)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
  (Index levelRow signal_product at_level at_public product)
variable (k : ℕ) {b l u h : ℕ} {δ : ℝ}
local notation "N" => dimension k
local notation "Obs" => HelperEntropy.Observation k
local notation "S" => StoredParity.Circuit.wires k
local notation "O" => StoredParity.Circuit.View k
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "Pool" => Fin l ↪ Fin (dimension k)

local notation "Coins" => Bits l

local notation "Move" => Bits (dimension k) → HelperEntropy.Observation k
local notation "Plan" => Bool → Bits l → StoredParity.Circuit.View k → (Fin h ↪ Fin l)
local notation "Act" => Bool → Bits l → ViewObserver k
local notation "Tag" => Bits (dimension k) → Bool
local notation "rsv" => NativeMoment.reserve k
def Stable (ρ : Plan) (D : Act) := ∀ c w X v,
  let r := assign (ρ c w X) w v
  ρ c r X = ρ c w X ∧ vote (D c r) X = vote (D c w) X

def Tests (u p : ℕ) (ρ : Plan) :=
  ∀ c w y, Builds S {fun X ↦ decide (¬Good u y (ρ c w X))} p

noncomputable def gate (ρ : Plan) (D : Act) (y : Coins) (z : Bool) : Act :=
  fun c r X ↦ if decide (¬Good rsv y (ρ c r X)) then pure false
    else if z then pure true else D c r X

theorem gate_size {a p : ℕ} (ρ : Plan) (he : Tests k rsv a ρ)
    (D : Act) (hd : ∀ c r, Mixture S (D c r) p) (y : Coins) (z c : Bool) (r : Coins) :
    Mixture S (gate k ρ D y z c r) (p+a+1) := by
  obtain ⟨I,inst,t,f,ht,hs,hf,hv⟩ := hd c r
  let op := fun x u : Bool ↦ if u then false else if z then true else x
  let flag := fun X ↦ decide (¬Good rsv y (ρ c r X))
  refine ⟨I,inst,t,fun i X ↦ op (f i X) (flag X),ht,hs,
    fun i ↦ combine (hf i) (he c r y) op,?_⟩
  intro X
  change Sketch.accept (if flag X then pure false else if z then pure true else D c r X) = _
  cases hx : flag X <;> cases z <;> simp [op,hx,← Finset.sum_mul,hs,hv X]

theorem gate_value (ρ : Plan) (D : Act) (y : Coins) (z c : Bool) (w : Coins) (X : O) :
    vote (gate k ρ D y z c w) X = if Good rsv y (ρ c w X) then
      (if z then 1 else vote (D c w) X) else 0 := by
  by_cases h : Good rsv y (ρ c w X) <;> cases z <;> simp [vote,gate,h]

theorem gate_stable (ρ : Plan) (D : Act) (hs : Stable k ρ D)
    (y : Coins) (z : Bool) : Stable k ρ (gate k ρ D y z) := by
  intro c w X v
  obtain ⟨he,hd⟩ := hs c w X v
  refine ⟨he,?_⟩
  rw [gate_value,gate_value,he,hd]

theorem gate_support (L : Pool) (y : Coins) (hu : rsv ≤ N)
    (ρ : Plan) (D : Act) (hs : Stable k ρ D) (z : Bool)
    (c : Tag) (hc : ConstantOn k L y c) (Z : Move) (hZ : ConstantOn k L y Z)
    (X : Obs) :
    Supported rsv (fun s ↦ vote (gate k ρ D y z (c s) (coins L y s)) (save (X + Z s))) := by
  let E := fun s ↦ ρ (c s) (coins L y s) (save (X + Z s))
  apply support L y hu E
  · intro s
    rw [vote,abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_mono ENNReal.one_ne_top probOutput_le_one |>.trans_eq ENNReal.toReal_one
  · intro s ht
    by_contra hf
    exact ht (by rw [gate_value,ite_eq_right hf])
  intro s t h
  obtain ⟨h,v,hv⟩ := h
  simp only [E,← hc s t h,← hZ s t h,hv]
  exact gate_stable k ρ D hs y z _ _ _ v

end

end FormalProof4FHE.LWE.GSWOneCircular.ActiveShift
