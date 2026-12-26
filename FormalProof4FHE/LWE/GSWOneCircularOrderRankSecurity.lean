import FormalProof4FHE.LWE.GSWOneCircularOrderRankAverage

/-! # Exponential rank for the control row permutations of a fresh key -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.OrderRank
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

open NativeParity (accept offset)
open NativePublic (run)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary

open NativeFixedBody (patch setBody)
open ResponseLabel (gap fixAt)
open RowSwap (active two_stages mix_same mix_zero)

/-! ## Combining levels with an exceptional set of secrets and responses -/

section

variable (k : ℕ) {u l : ℕ}
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "mark" => stamp (native k) (publicSamples k)
local notation "rawTest" D:arg => liftObserver (native k) (dimension k) (publicSamples k) D
local notation "gapOf" => advantage (native k) N (publicSamples k) (fresh k)
local notation "S" => StoredParity.Circuit.wires k
local notation "Body" => Correction.Affine.Body k

open NativeParity (Control conditional advantage_le control_of_offset)
open NativeAux (mix combined combine)
open NativeHints (observeBody translated)

variable {r b : ℕ} {δ : ℝ}

local notation "cost" P:arg => Polynomial.eval k (queryPoly (NativeFixedBody.budget P))
open NativeShift (shifted shift_blank shift_ideal shifted_gates)

noncomputable def miss (D : offer) : ℝ :=
  𝔼 v, 𝔼 s, if Admits k D v s then (0:ℝ) else 1

theorem exceptional {I L : Type} [Fintype I] [Nonempty I] [Fintype L] [DecidableEq L] (w : I → L)
    (f : I → ℝ) (good : I → Prop) (hf : ∀ s, f s ≤ 1) (hδ : 0 ≤ δ)
    (h : ∀ s, good s → (𝔼 x, if w s = w x then f s else 0) ≤ δ) :
    (𝔼 s, f s) ≤ (Fintype.card L : ℝ) * δ + 𝔼 s, if good s then (0:ℝ) else 1 := by
  let trim := fun s ↦ if good s then f s else 0
  have hh (s : I) : (𝔼 x, if w s = w x then trim s else 0) ≤ δ := by
    by_cases ht : good s
    · simpa only [trim,ite_eq_left ht] using h s ht
    simp only [trim,ite_eq_right ht,ite_self,Finset.expect_const Finset.univ_nonempty,hδ]
  refine le_trans ?_ (add_le_add (combine_levels w trim hδ hh) le_rfl)
  rw [← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun s _ ↦ ?_
  by_cases ht : good s
  · simp only [trim,ite_eq_left ht,add_zero,le_refl]
  simp only [trim,ite_eq_right ht,zero_add,hf s]

theorem point (P : Polynomial ℕ) (hp : AdviceRank.Bound k (cost P) δ) (hδ : 0 ≤ δ)
    (D : offer) (hd : Mixture S D (P.eval k)) (v : Body) :
    (𝔼 s, gap k s (fixAt k s v D)) ≤
      ((N:ℝ)+1) * N * (δ+δ) + 𝔼 s, if Admits k D v s then (0:ℝ) else 1 := by
  have hf (s : Ks) : gap k s (fixAt k s v D) ≤ 1 := by
    have ha := NativeParity.run_range (fresh k) s (mark s) (rawTest (fixAt k s v D))
    have hb := NativeParity.run_range (fresh k) s 0 (rawTest (fixAt k s v D))
    exact abs_sub_le_iff.mpr ⟨by linarith only [ha.2,hb.1],by linarith only [hb.2,ha.1]⟩
  have he := exceptional (label k) (fun s ↦ gap k s (fixAt k s v D)) (Admits k D v)
    hf (add_nonneg hδ hδ) (fun s h ↦ by_secret k P hp D hd v s h)
  simpa only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_add,Nat.cast_one] using he

theorem finite (P : Polynomial ℕ) (hp : AdviceRank.Bound k (cost P) δ) (hδ : 0 ≤ δ)
    (D : offer) (hd : Mixture S D (P.eval k)) :
    gapOf D ≤ ((N:ℝ)+1) * N * (δ+δ) + miss k D := by
  refine (NativeParity.advantage_le k D).trans ?_
  refine (Finset.expect_le_expect (s := Finset.univ)
    (fun s _ ↦ ResponseLabel.integrate k s D)).trans ?_
  rw [Finset.expect_comm]
  refine (Finset.expect_le_expect (s := Finset.univ)
    (fun v _ ↦ point k P hp hδ D hd v)).trans_eq ?_
  rw [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty]
  rfl

end

/-! ## Testing all simultaneous control row permutations -/

section

variable (k : ℕ) {u l : ℕ}
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "rawTest" D:arg => liftObserver (native k) (dimension k) (publicSamples k) D
local notation "Mask" => PlantedMasks.Mask k
local notation "Body" => Correction.Affine.Body k

open NativeParity (Control conditional advantage_le control_of_offset)
open NativeAux (mix combined combine)
open NativeHints (observeBody translated)

variable {r b : ℕ} {δ : ℝ}

local notation "quota" => NativeHints.budget k
local notation "select" X:arg Y:arg => Affine.Digits.Splice.select k (active k) X Y
open NativeShift (shifted shift_blank shift_ideal shifted_gates)

local notation "Perm" => Equiv.Perm (Fin (dimension k))

noncomputable def orbit (D : offer) (v : Body) (B : Mask) : Matrix Mask Perm ℝ :=
  Matrix.of fun A σ ↦ accept (rawTest D) (select (rows (fun _ ↦ σ) A,v) (B,v))

theorem simultaneous (s : Ks) :
    ∃ π : Ks → Perm, (∀ x, π x (anchor k s) = anchor k s) ∧
      ∀ x, label k s = label k x → ∀ i, x (π x i) = s i := by
  have he (x : Ks) : ∃ τ : Perm, τ (anchor k s) = anchor k s ∧
      (label k s = label k x → ∀ i, x (τ i) = s i) := by
    by_cases h : label k s = label k x
    · obtain ⟨τ,hp,he⟩ := pin s x (anchor k s) (Prod.mk.inj h).1 (same_level k s x h)
      exact ⟨τ,hp,fun _ ↦ he⟩
    exact ⟨Equiv.refl _,rfl,fun hh ↦ (h hh).elim⟩
  choose π hπ hm using he
  exact ⟨π,hπ,hm⟩

theorem of_orbit (D : offer) (v : Body)
    (h : ∀ B, (orbit k D v B).rank ≤ quota) : Fits k D v := by
  intro B s
  obtain ⟨π,hπ,hm⟩ := simultaneous k s
  refine ⟨fun x _ ↦ π x,fun x _ ↦ hπ x,fun x h _ ↦ hm x h,?_⟩
  exact (Matrix.rank_submatrix_le (orbit k D v B) id π).trans (h B)

theorem of_protocol (D : offer) (v : Body)
    (h : ∀ B, ∃ l ≤ quota, Mask.Protocol l (orbit k D v B)) : Fits k D v := by
  apply of_orbit
  intro B
  obtain ⟨l,hl,hp⟩ := h B
  exact (NativeProtocol.protocol_rank hp).trans hl

end

/-! ## Exponential rank in the original stored comparison -/

section

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open Tangent.Clique.Direct.Flip.Original (size size_eq)

theorem original (hl : Hard dimension) (P : Polynomial ℕ)
    (D : ∀ i, ViewObserver i) (he : Small D P)
    (hc : negligible (fun i ↦ ENNReal.ofReal (miss i (D i)))) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (D i))) := by
  obtain ⟨ε,hε,h⟩ := AdviceRank.security hl (queryPoly (NativeFixedBody.budget P))
  have ht := scaled ((size+1)*size) (negligible_ofReal_add hε hε)
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add ht hc)
  filter_upwards [h] with i hi
  apply ENNReal.ofReal_le_ofReal
  refine le_trans (finite i P hi.2 hi.1 (D i) (he i)) ?_
  rw [Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_one,size_eq,
    Nat.cast_mul (dimension i+1) (dimension i),Nat.cast_add (dimension i) 1,Nat.cast_one]

theorem averaged (hl : Hard dimension) (P : Polynomial ℕ)
    (D : ∀ i, ViewObserver i) (he : Small D P)
    (hc : ∀ᶠ i in atTop, ∀ v s, Admits i (D i) v s) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (D i))) := by
  apply original hl P D he
  refine negligible_of_eventuallyLE ?_ DiscreteGaussianTail.half_pow_negligible
  filter_upwards [hc] with i hi
  simp [miss,hi]

theorem simultaneous_rank (hl : Hard dimension) (P : Polynomial ℕ)
    (D : ∀ i, ViewObserver i) (he : Small D P)
    (hc : ∀ᶠ i in atTop, ∀ v B, (orbit i (D i) v B).rank ≤ NativeHints.budget i) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (D i))) := by
  exact averaged hl P D he (hc.mono fun i hi v ↦ of_fixed i _ v (of_orbit i _ v (hi v)))

theorem protocols (hl : Hard dimension) (P : Polynomial ℕ)
    (D : ∀ i, ViewObserver i) (he : Small D P)
    (hc : ∀ᶠ i in atTop, ∀ v B, ∃ l ≤ NativeHints.budget i,
      Mask.Protocol l (orbit i (D i) v B)) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (D i))) := by
  exact averaged hl P D he (hc.mono fun i hi v ↦ of_fixed i _ v (of_protocol i _ v (hi v)))

end

end FormalProof4FHE.LWE.GSWOneCircular.OrderRank
