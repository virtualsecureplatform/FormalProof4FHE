import FormalProof4FHE.LWE.GSWOneCircularMaskCoinsSecurity

/-! # An affine experiment with random shifts -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.SharedShift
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

/-! ## Shared or independent random scalars on the internal mask positions -/

section

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe_mark)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
  (Index levelRow signal_product at_level at_public product)
variable (k : ℕ) {b l u h : ℕ} {δ : ℝ}
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "offer" => ViewObserver k
local notation "rawTest" D:arg => liftObserver (native k) (dimension k) (publicSamples k) D
local notation "S" => StoredParity.Circuit.wires k
local notation "O" => StoredParity.Circuit.View k
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "sample" => Tangent.Twin.fixed (fresh k) (count k)
local notation "Q" => StoredParity.signal (native k) pub
local notation "Pool" => Fin l ↪ Fin (dimension k)

local notation "Coins" => Bits l

local notation "Shared" => Bits l → ViewObserver k
local notation "realView" => GSWOneCircular.real (native k) (dimension k) (publicSamples k) (fresh k)

/-- A copy of the stored view with a fixed vector of mask shifts. -/
noncomputable def view (L : Pool) (r : Coins) : ProbComp O := do
  let s ← $ᵗ Ks
  let X ← sample s
  return save (X + (0,phase k L s r))

noncomputable def moved (L : Pool) (r : Coins) (D : offer) : offer :=
  shifted k D (stamp k L r,0)

noncomputable def undo (L : Pool) (D : offer) : Shared :=
  fun r ↦ shifted k D (-(stamp k L r,0))

theorem undo_size (P : Polynomial ℕ) (L : Pool) (D : offer) (hd : Mixture S D (P.eval k))
    (r : Coins) : Mixture S (undo k L D r) ((queryPoly P).eval k) :=
  shifted_gates k P D hd _

theorem average_view {α β : Type} [Fintype α] [Nonempty α] [SampleableType α]
    (B : α → ProbComp β) (D : β → ProbComp Bool) :
    score (($ᵗ α) >>= B) D = 𝔼 x, score (B x) D := by
  simp only [score,bind_assoc,PartialSearch.event,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]

theorem score_view (L : Pool) (r : Coins) (D : offer) :
    score (view k L r) D = 𝔼 s, run (fresh k) s (stamp k L r,Q s) (rawTest D) := by
  unfold view
  rw [average_view]
  apply Finset.expect_congr rfl
  intro s _
  rw [MaskCoins.translate]
  simp only [run,score,bind_assoc,LawfulMonad.pure_bind,MaskCoins.phase]
  rfl

theorem at_key (L : Pool) (r : Coins) (D : offer) (s : Ks) :
    run (fresh k) s (stamp k L r,Q s) (rawTest D) = observe k (moved k L r D) s s := by
  rw [← ControlSlots.real]
  unfold run
  have he (X : Obs) :
      (rawTest (moved k L r D)) (X + (0,Q s)) = (rawTest D) (X + (stamp k L r,Q s)) := by
    rw [moved,show rawTest (shifted k D (stamp k L r,0)) =
      (fun Y ↦ (rawTest D) (Y+(stamp k L r,0))) from
        funext (fun Y ↦ NativeMirror.shift_save k D _ Y)]
    simp only [add_assoc,Prod.mk_add_mk,zero_add,add_zero]
  simp only [he]

theorem score_moved (L : Pool) (r : Coins) (D : offer) :
    score (view k L r) D = score realView (moved k L r D) := by
  rw [score_view,Complement.real_score]
  simp only [at_key,observe_mark]

theorem recover (L : Pool) (r : Coins) (D : offer) :
    score (view k L r) (undo k L D r) = score realView D := by
  rw [score_moved,Complement.real_score,Complement.real_score]
  apply Finset.expect_congr rfl
  intro s _
  have he : rawTest (moved k L r (undo k L D r)) = rawTest D := by
    funext X
    change shifted k (shifted k D _) _ (save X) = D (save X)
    rw [NativeMirror.shift_save,NativeMirror.shift_save,add_neg_cancel_right]
  rw [← observe_mark,← observe_mark,← ControlSlots.real,← ControlSlots.real,he]

end

/-! ## Conditional secret bits after revealing a subset of the shifts -/

section

variable {n l u h : ℕ}
local notation "K" => Bits n
local notation "Pool" => Fin l ↪ Fin n
local notation "Tickets" => Bits u

local notation "Aux" => Fin h ↪ Fin l
local notation "Hidden" => Bits h
local notation "Coins" => Bits l

/-- The sampled bits off the hidden positions remain fixed. -/
noncomputable def expand (L : Pool) (e : Aux) (s : K) (w : Coins) (y : Hidden) : Coins :=
  assign e (coins L w s) y

theorem match_bits (L : Pool) (e : Aux) (s : K) (w : Coins) (y : Hidden)
    (a : Fin u ↪ Fin h) (x : Tickets) :
    let t := assign ((a.trans e).trans L) s x
    coins L (expand L e s w y) t = assign e w (coins (e.trans L) y t) := by
  dsimp only
  funext i
  by_cases hi : i ∈ Set.range e
  · obtain ⟨j,rfl⟩ := hi
    rw [coins_at,expand,assign_at,assign_at,coins_at]
    rfl
  have ht : L i ∉ Set.range ((a.trans e).trans L) := by
    rintro ⟨j,hj⟩
    exact hi ⟨a j,L.injective hj⟩
  simp only [coins_at,expand,assign_out _ _ _ i hi,assign_out _ _ _ _ ht]
  simp

theorem agrees (L : Pool) (e : Aux) (s : K) (w : Coins) (y : Hidden)
    (a : Fin u ↪ Fin h) (ha : ∀ i, y (a i) = true) :
    ∀ i, expand L e s w y (a.trans e i) = true := by
  intro i
  exact (assign_at e _ y (a i)).trans (ha i)

end

/-! ## Affine signals with arbitrary shifts fixed at the disclosed positions -/

section

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe_mark)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
  (Index levelRow signal_product at_level at_public product)
variable (k : ℕ) {b l u h : ℕ} {δ : ℝ}
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "rawTest" D:arg => liftObserver (native k) (dimension k) (publicSamples k) D
local notation "S" => StoredParity.Circuit.wires k
local notation "pub" => publicSamples k
local notation "idealView" => GSWOneCircular.ideal (native k) N pub
local notation "fair" => ($ᵗ (HelperEntropy.Observation k))
local notation "Q" => StoredParity.signal (native k) pub
local notation "Pool" => Fin l ↪ Fin (dimension k)

local notation "Coins" => Bits l

local notation "Aux" => Fin h ↪ Fin l
local notation "Hidden" => Bits h
local notation "Views" => Bits (dimension k) → Bits l → ViewObserver k
local notation "bill" => δ + (1/2:ℝ)^k

noncomputable def loss (L : Pool) (F : Views) (s : Ks) (r : Coins) :=
  |run (fresh k) s (stamp k L r,Q s) (rawTest (F s r)) - score idealView (F s r)|

theorem loss_eq (L : Pool) (F : Views) (s : Ks) (r : Coins) :
    loss k L F s r = |run (fresh k) s (0,MaskCoins.phase k L s r) (rawTest (F s r)) -
      score fair (rawTest (F s r))| := by
  rw [loss,MaskCoins.translate,ControlRequests.ideal_score]
  rfl

theorem conditional (P : Polynomial ℕ) (hp : RowSwap.Price k u ((queryPoly P).eval k) b δ)
    (L : Pool) (e : Aux) (w : Coins)
    (z : Ks → Coins → Fin b) (D : Fin b → offer) (hd : ∀ i, Mixture S (D i) (P.eval k))
    (s : Ks) (y : Hidden) (a : Fin u ↪ Fin h) (ha : ∀ i, y (a i) = true) :
    (𝔼 x, let t := assign ((a.trans e).trans L) s x
      loss k L (fun f r ↦ D (z f r)) t (assign e w (coins (e.trans L) y t))) ≤ δ := by
  let v := expand L e s w y
  let t := assign ((a.trans e).trans L) s
  let r := fun x ↦ assign e w (coins (e.trans L) y (t x))
  obtain ⟨C,hk,_,hc⟩ := MaskCoins.chart k L v s (a.trans e) (agrees L e s w y a ha)
  have hv (x) : C.shift x = MaskCoins.phase k L (t x) (r x) := by
    rw [hc,hk,Function.comp_apply,MaskCoins.signal,show coins L v (assign ((a.trans e).trans L)
      s x) = r x from match_bits L e s w y a x]
  have he := SecretCube.compare k P hp C (fun x ↦ z (t x) (r x)) D hd
  simp only [hv,hk] at he
  simp only [loss_eq]
  exact he

theorem restricted (P : Polynomial ℕ) (hp : RowSwap.Price k u ((queryPoly P).eval k) b δ)
    (hδ : 0 ≤ δ) (L : Pool) (e : Aux) (w : Coins) (hl : 3*(u+k) ≤ h)
    (z : Ks → Coins → Fin b) (D : Fin b → offer) (hd : ∀ i, Mixture S (D i) (P.eval k)) :
    (𝔼 v, 𝔼 s, loss k L (fun f r ↦ D (z f r)) s (assign e w v)) ≤ bill := by
  let F := fun s r ↦ D (z s r)
  let f := fun s v ↦ loss k L F s (assign e w v)
  have he (y : Hidden) :
      (𝔼 s, f s (coins (e.trans L) y s)) ≤ δ + NativeWord.penalty u y := by
    by_cases hy : u ≤ (NativeWord.ones y).card
    · obtain ⟨a,ha⟩ := NativeWord.select y hy
      rw [← MaskCoins.assign_uniform ((a.trans e).trans L)]
      refine le_add_of_le_of_nonneg ?_ (by unfold NativeWord.penalty; positivity)
      exact Finset.expect_le Finset.univ_nonempty fun s _ ↦
        conditional k P hp L e w z D hd s y a ha
    have hu := NativeWord.penalty_large _ (show (NativeWord.ones y).card ≤ u from le_of_not_ge hy)
    refine Finset.expect_le Finset.univ_nonempty fun s _ ↦
      le_trans ?_ (le_add_of_nonneg_of_le hδ hu)
    exact ControlSlots.unit_gap (NativeParity.run_range _ _ _ _) (ControlSlots.prob _ _)
  change (𝔼 v, 𝔼 s, f s v) ≤ _
  rw [Finset.expect_comm,MaskCoins.coins_uniform (e.trans L) f]
  refine (Finset.expect_le_expect fun y _ ↦ he y).trans ?_
  rw [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty]
  exact add_le_add le_rfl (NativeWord.penalty_le hl)

end

end FormalProof4FHE.LWE.GSWOneCircular.SharedShift
