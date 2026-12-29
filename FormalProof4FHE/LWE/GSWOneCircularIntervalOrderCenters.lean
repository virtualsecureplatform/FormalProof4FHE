import FormalProof4FHE.LWE.GSWOneCircularResponseOrderSecurity

/-! # From the genuine key to signed changes on internal pairs -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.IntervalOrder
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction hiding mass
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open IntervalCover (noise)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open FreeSet (aux)

open IntervalBits (frame out)
open IntervalDepth (law real_signal)

open DigitErase (Limited)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow)

open NativeParity (offset_run)
open IntervalFifteen (center offset_center)
open OuterLWE (value Close)
open ResponseOrder (stop)

/-! ## An average over the sets of positions used by one randomized test -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "view" => StoredParity.Circuit.View k
local notation "g" => native k
local notation "pub" => publicSamples k
local notation "Rows" => Finset (Fin (dimension k))
local notation "m" => FreeSet.amount k
local notation "K" => (k+1)
local notation "w" => width (FreeSet.index k)
local notation "D₀" => aux k
local notation "µ" => noise k
local notation "idealView" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "mark" => stamp (native k) (publicSamples k)
local notation "S" => StoredParity.Circuit.wires k
local notation "pureD" f:arg => (fun X ↦ (pure (f X) : ProbComp Bool))
local notation "fee" ε:arg => IntervalFifteen.price k ε
local notation "adv" => advantage (native k) (dimension k) (publicSamples k) (noise k)

def Large (T : Finset Rows) :=
  ∃ a : ℕ, (∀ A ∈ T, A.card = a) ∧ (2*a+1)^D₀ * 2^(2*w) ≤ T.card

theorem large {T : Finset Rows} (ht : K^m ≤ T.card) (hs : ∀ A ∈ T, A.card = m)
    (hk : FreeSet.Ready k) : Large k T :=
  ⟨m,hs,(FreeSet.capacity k hk.2.1).trans ht⟩

theorem nonempty {T : Finset Rows} (ht : Large k T) : Nonempty T := by
  obtain ⟨a,_,h⟩ := ht
  exact (Finset.card_pos.mp (lt_of_lt_of_le (by positivity) h)).to_subtype

variable {T : Finset (Finset (Fin (dimension k)))} [Nonempty T]
  {D : ViewObserver k} {b : ℕ} {ε : ℝ}

theorem projected (ht : Large k T) (hd : Mixture S D b)
    (hc : ∀ f : view → Bool, Builds S {f} b → Close k µ (pureD f) D₀ ε) (t : Ks) :
    (𝔼 A : T, |value k µ D (FreeSet.move A.val t) (center k t) - score idealView D|) ≤
      fee ε := by
  let _ : Fintype (view) := Fintype.ofEquiv _ (encoding g N pub).symm
  let P := fun (_ : Unit) (A : T) ↦ IntervalFifteen.fixed k
    (fun _ ↦ center k t) (FreeSet.move A.val t)
  obtain ⟨f,hf,he⟩ := NativeHints.for_labels (fun _ : T ↦ ()) (fun _ ↦ D) (fun _ ↦ hd)
    P (fun _ _ ↦ idealView)
  simp only [P,IntervalFifteen.fixed_score] at he
  obtain ⟨a,ha,ht⟩ := ht
  have hu := FreeSet.energy k t ha ht
  exact he.trans (ProjectedBatch.translated_bound k µ _ _ hu _ (hc _ (hf ())) (fun _ ↦ center k t))

noncomputable def atSet (D : offer) (A : Rows) (s : Ks) :=
  value k µ D s (center k (FreeSet.move A s))

theorem average (ht : Large k T) (hd : Mixture S D b)
    (hc : ∀ f : view → Bool, Builds S {f} b → Close k µ (pureD f) D₀ ε) :
    (𝔼 A : T, 𝔼 s, |atSet k D A.val s - score idealView D|) ≤ fee ε := by
  let H (t : Ks) (A : T) :=
    |value k µ D (FreeSet.move A.val t) (center k t) - score idealView D|
  have hh : (𝔼 A, 𝔼 t, H t A) ≤ fee ε := by
    rw [Finset.expect_comm]
    exact Finset.expect_le Finset.univ_nonempty fun t _ ↦ projected k ht hd hc t
  refine le_trans (le_of_eq ?_) hh
  refine Finset.expect_congr rfl fun A _ ↦ ?_
  symm
  refine Fintype.expect_equiv (FreeSet.move A.val) _ _ fun t ↦ ?_
  have he : FreeSet.move A.val (FreeSet.move A.val t) = t := (FreeSet.move A.val).symm_apply_apply t
  simp only [H,atSet,he]

noncomputable def charge (D : offer) (A : Rows) :=
  𝔼 s, |law k µ mark s D - atSet k D A s|

theorem actual (ht : Large k T) (hd : Mixture S D b)
    (hc : ∀ f : view → Bool, Builds S {f} b → Close k µ (pureD f) D₀ ε) :
    IntervalFifteen.bias k mark D ≤ (𝔼 A : T, charge k D A.val) + fee ε := by
  refine le_trans ?_ (add_le_add le_rfl (average k ht hd hc))
  rw [← Finset.expect_add_distrib]
  refine Finset.le_expect Finset.univ_nonempty fun A _ ↦ ?_
  rw [charge,← Finset.expect_add_distrib]
  exact Finset.expect_le_expect fun s _ ↦ abs_sub_le _ (atSet k D A.val s) _

theorem finite (hk : FreeSet.Ready k) (ht : Large k T) (hd : Mixture S D b)
    (hc : ∀ f : view → Bool, Builds S {f} b → Close k µ (pureD f) D₀ ε) :
    adv D ≤ (𝔼 A : T, charge k D A.val) + fee ε + fee ε := by
  exact (IntervalFifteen.compare k D).trans (add_le_add (actual k ht hd hc)
    (IntervalFifteen.pure_bound k hd 0 (fun _ hf ↦ ActiveSet.zero_bias k hk _ (hc _ hf))))

end

/-! ## The signed change at high internal products -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "W" => width k
local notation "I" => Fin (dimension k)
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "g" => native k
local notation "pub" => publicSamples k
local notation "Y" => Affine.Body k
local notation "R" => ZMod (modulus k)
local notation "Col" => Fin (count k)
local notation "signal" => StoredParity.signal (native k) (publicSamples k)
local notation "Fun" => HelperEntropy.Observation k → ℝ
local notation "Mask" => PlantedMasks.Mask k
local notation "Rows" => Finset (Fin (dimension k))
local notation "w" => width (FreeSet.index k)
local notation "δ₀" => IntervalBits.loss k (width (FreeSet.index k))
local notation "µ" => noise k
local notation "level" => Fin (TFHE.Gadget.Base.Parameters.levels (native k))

noncomputable def change (A : Rows) (s : Ks) : Y := fun c ↦
  if W-w ≤ stop k c then (-SparseClique.shift k s A) c else 0

noncomputable def small (A : Rows) (s : Ks) : Y := -SparseClique.shift k s A - change k A s

theorem support {A : Rows} {s : Ks} {c : Col} (hc : change k A s c ≠ 0) :
    ∃ (i j : I) (l : Fin W), i ∈ A ∧ j ∈ A ∧ i ≠ j ∧ W-w ≤ l.val ∧
      c = levelRow k (i,j.succ) l ∧ (change k A s c = 2^l.val ∨ change k A s c = -(2^l.val)) := by
  unfold change at hc ⊢
  split at hc
  next h =>
    obtain ⟨i,j,l,hi,hj,hn,rfl,he⟩ := SecretFilter.supported k s A c hc
    rw [ite_eq_left h]
    erw [ResponseOrder.level k i j.succ l] at h
    exact ⟨i,j,l,hi,hj,hn,h,rfl,he⟩
  exact (hc rfl).elim

theorem low (A : Rows) (s : Ks) (c : Col) :
    (LatticeCrypto.centeredRepr (small k A s c)).natAbs ≤ 2^(W-w) := by
  have hz : (LatticeCrypto.centeredRepr (0:R)).natAbs ≤ 2^(W-w) := by
    rw [← Nat.cast_zero]
    exact (TFHE.NoiseBounds.centeredRepr_natCast_natAbs_le _).trans (Nat.zero_le _)
  rw [small,Pi.sub_apply,change]
  split
  · rwa [sub_self]
  next hl =>
    rw [sub_zero]
    by_cases hc : (-SparseClique.shift k s A) c = 0
    · rwa [hc]
    obtain ⟨i,j,l,_,_,_,rfl,he⟩ := SecretFilter.supported k s A c hc
    erw [ResponseOrder.level k i j.succ l] at hl
    have ht : (LatticeCrypto.centeredRepr ((2:R)^l.val)).natAbs ≤ 2^(W-w) := by
      rw [show (2:R) = ↑(2:ℕ) by simp,← Nat.cast_pow]
      exact (TFHE.NoiseBounds.centeredRepr_natCast_natAbs_le _).trans
        (Nat.pow_le_pow_right (by decide) (by omega))
    rcases he with he|he
    · rwa [he]
    rwa [he,LatticeCrypto.centeredRepr_natAbs_neg]

theorem smooth_error (A : Rows) (s : Ks) (F : offer) (v : Y) :
    |IntervalDepth.observe k µ F s (v + small k A s) - IntervalDepth.observe k µ F s v| ≤ δ₀ := by
  rw [IntervalBits.formula,IntervalBits.formula]
  apply PlantedMasks.uniform_bound
  intro X
  unfold IntervalBits.trial
  rw [← add_assoc (binaryEmbed s ᵥ* X)]
  exact (abs_probOutput_toReal_sub_le_tvDist _ _).trans
    (Affine.Lossy.flood _ _ _ _ _ (low k A s)
      (fun b ↦ F (storeTranscript g (n := N) (p := pub) (X,b))))

theorem recover (A : Rows) (s : Ks) (F : offer) :
    |atSet k F A s - IntervalDepth.observe k µ F s (signal s + change k A s)| ≤ δ₀ := by
  unfold atSet
  rw [value,offset_run,offset_center,SecretFilter.signed]
  have hh : signal s - SparseClique.shift k s A = signal s + change k A s + small k A s := by
    unfold small
    abel
  rw [hh]
  exact smooth_error k A s F _

def Unchanged (A : Rows) (G : Fun) :=
  ∀ (s : Ks) (B : Mask) (v : Y), G (B,v + change k A s) = G (B,v)

theorem still {A : Rows} {G : Fun} (hg : Unchanged k A G) (s : Ks) :
    DigitErase.response k µ G s (signal s + change k A s) =
      DigitErase.response k µ G s (signal s) := by
  apply congrArg (expectation (ProbComp.sampleIID M µ))
  funext e
  refine Finset.expect_congr rfl fun B _ ↦ ?_
  simp only [frame,add_right_comm (signal s) (change k A s) e,
    ← add_assoc _ (signal s + e) (change k A s)]
  exact hg s B _

theorem compare {A : Rows} {D : offer} {G : Fun} {δ : ℝ} (hg : Unchanged k A G)
    (hf : Limited k (out k D-G) δ) :
    charge k D A ≤ δ + δ + δ₀ := by
  let v (s : Ks) := signal s + change k A s
  refine le_trans ?_ (add_le_add (add_le_add (DigitErase.close k hf µ signal)
    (DigitErase.close k hf µ v)) le_rfl)
  rw [← Finset.expect_const (ι := Ks) Finset.univ_nonempty δ₀,
    ← Finset.expect_add_distrib,← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun s _ ↦ ?_
  rw [real_signal,DigitErase.observed]
  have hh := recover k A s D
  rw [DigitErase.observed,abs_sub_comm] at hh
  simp only [v,still k hg]
  exact (abs_sub_le _ _ _).trans (add_le_add ((abs_sub_le _ _ _).trans
    (add_le_add le_rfl (abs_sub_comm _ _).le)) hh)

end

end FormalProof4FHE.LWE.GSWOneCircular.IntervalOrder
