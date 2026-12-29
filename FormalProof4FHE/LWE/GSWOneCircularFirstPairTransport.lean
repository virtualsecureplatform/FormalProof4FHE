import FormalProof4FHE.LWE.GSWOneCircularFirstPairLift

/-! # Transport of one change through the full interval sampler -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.FirstPair
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open IntervalCover (noise radiusAt)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open FreeSet (aux)

open NativeHints (address)
open NativeShift (shifted)
open IntervalTriangle (Table)
open PairedShift (pulse)
open SecretFilter (translated)

/-! ## Restoring the lower levels with the original interval error -/

section
variable (k : ℕ)
local notation "q" => modulus k
local notation "offer" => ViewObserver k
local notation "p" => modulus (FreeSet.index k)
local notation "r" => width (FreeSet.index k) / 3
local notation "a" => width k - width (FreeSet.index k) / 3
local notation "u" => 2^(width k-width (FreeSet.index k)/3)
local notation "R" => ZMod (modulus k)
local notation "I" => Fin (dimension k)
local notation "Col" => Fin (count k)
local notation "Obs" => HelperEntropy.Observation k
local notation "save" => storeTranscript (native k) (n := dimension k) («p» := publicSamples k)

variable (e : Fin (aux k) ⊕ Fin (dimension k-aux k) ≃ Fin (dimension k))
local notation "mag" => LatticeCrypto.centeredRepr

theorem distance {i j : I} (hij : i < j) (c : Col) :
    (mag ((pulse k i j - clip k i j) c)).natAbs ≤ u := by
  have hz : (mag (0:R)).natAbs ≤ u := by
    rw [← Nat.cast_zero]
    exact (centeredRepr_natCast_natAbs_le _).trans (Nat.zero_le _)
  rw [Pi.sub_apply,pulse,clip]
  cases hx : address k c with
  | none => simpa using hz
  | some q' =>
    obtain ⟨x,y,t⟩ := q'
    by_cases hm : Hits k i j x y
    · by_cases he : a ≤ t.val
      · simpa [hm,he,ordered k hij] using hz
      simp only [ordered k hij,hm,true_and,ite_true,ite_eq_right he,sub_zero]
      rw [← show ((2^t.val:ℕ) : R) = (2:R)^t.val by simp]
      exact (centeredRepr_natCast_natAbs_le _).trans
        (Nat.pow_le_pow_right (by decide) (le_of_not_ge he))
    simpa [hm,ordered k hij] using hz

theorem low_change (F : offer) {i j : I} (hij : i < j) :
    |translated k F (0,clip k i j) - translated k F (0,pulse k i j)| ≤ IntervalBits.loss k r := by
  have hh : ((0,pulse k i j) : Obs) = (0,clip k i j) + (0,pulse k i j - clip k i j) := by
    rw [Prod.mk_add_mk,add_zero,add_sub_cancel]
  rw [hh,← SecretFilter.diff]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty ?_)
  intro s _
  unfold SecretFilter.bias
  rw [abs_sub_comm,IntervalBits.formula,IntervalBits.formula]
  apply PlantedMasks.uniform_bound
  intro X
  unfold IntervalBits.trial
  rw [← add_assoc (binaryEmbed s ᵥ* X)]
  exact (abs_probOutput_toReal_sub_le_tvDist _ _).trans
    (Affine.Lossy.flood _ _ _ _ _ (distance k hij) (fun y ↦ F (save (X,y))))

end

/-! ## Transporting the single response translation to the full stored array -/

section
variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "q" => modulus k
local notation "J" => FreeSet.index k
local notation "d" => aux k
local notation "B" => narrowPrecision (FreeSet.index k)
local notation "g" => native k
local notation "pub" => publicSamples k
local notation "rad" => radiusAt k
local notation "retry" => retries k
local notation "offer" => ViewObserver k
local notation "a" => width k - width (FreeSet.index k) / 3
local notation "l" => 2^(width k - width (FreeSet.index k))
local notation "v" => 2^(width (FreeSet.index k)/3)
local notation "u" => 2^(width k-width (FreeSet.index k)/3)
local notation "Y" => Affine.Body k
local notation "D" => Fin (aux k)
local notation "realView" => GSWOneCircular.real (native k) (dimension k) (publicSamples k) (noise k)
local notation "part" => BatchTranscript (ZMod (modulus k)) (aux k) (count k)

variable (e : Fin (aux k) ⊕ Fin (dimension k-aux k) ≃ Fin (dimension k))
local notation "inc" i:arg => e (Sum.inl i)

def compiled (F : offer) : Table k → ProbComp Bool :=
  NativeTriangle.reader e g pub a F l u v rad retry

theorem move_body (F : offer) (y : Y) :
    NativeTriangle.move (Restriction.reduce e g pub F) (0,y) =
      Restriction.reduce e g pub (shifted k F (0,y)) := by
  have he (X : part) (t : Bits (N-d)) (A : Restriction.Masks q (N-d) M) :
      Restriction.extend e g pub t A (X+(0,y)) =
        Restriction.extend e g pub t A X + (0,y) := by
    apply Prod.ext
    · simp only [Restriction.extend,Prod.fst_add,add_zero]
    simp only [Restriction.extend,Prod.snd_add]
    abel
  funext X
  simp only [NativeTriangle.move,Restriction.reduce,he,liftObserver,NativeShift.shifted,
    IntervalCover.Circuit.Gates.Decode.unpack,readView_storeTranscript]

theorem transport (F : offer) {i j : D} (hij : i < j) (X : Table k) :
    compiled k e F (X + spike k (Triangle.rank i j hij)) =
      compiled k e (shifted k F (0,clip k (inc i) (inc j))) X := by
  unfold compiled NativeTriangle.reader
  rw [TableShift.transport e g pub a (IntervalTriangle.small_split k)
      (IntervalTriangle.lift k) rad retry _ _ (no_low k _),
    correction_eq,move_body]

theorem close (he : B ≤ v) (F : offer) :
    |score (IntervalTriangle.source k) (compiled k e F) - score realView F| ≤
      IntervalTriangle.cost k := by
  unfold score
  change |Pr[= true | IntervalTriangle.source k >>= compiled k e F].toReal -
    Pr[= true | GSWOneCircular.real g N pub (UniformInterval.sample q rad retry) >>= F].toReal| ≤ _
  rw [← probOutput_congr rfl (Core.block_law e g pub rad retry F)]
  have ht := NativeTriangle.block e g pub a (IntervalTriangle.small_split k)
    (IntervalTriangle.large_split k) (IntervalTriangle.lift k) (IntervalTriangle.factor k)
    (pow_dvd_pow 2 (IntervalTriangle.widths k).1) rfl rad retry B
    (IntervalTriangle.scales k he) (narrow J) (narrow_support_bound J) (Restriction.reduce e g pub F)
  exact ht.trans (le_add_of_nonneg_right (by unfold Recycle.cost; positivity))

end

/-! ## Equality of the paired and single-coordinate tests up to negligible cost -/

section
variable (k : ℕ)
local notation "B" => narrowPrecision (FreeSet.index k)
local notation "offer" => ViewObserver k
local notation "v" => 2^(width (FreeSet.index k)/3)
local notation "Y" => Affine.Body k
local notation "D" => Fin (aux k)
local notation "ix" => Fin (Nat.choose (aux k) 2)
local notation "realView" => GSWOneCircular.real (native k) (dimension k) (publicSamples k) (noise k)

variable (e : Fin (aux k) ⊕ Fin (dimension k-aux k) ≃ Fin (dimension k))
local notation "inc" i:arg => e (Sum.inl i)
local notation "ε₀" => IntervalTriangle.cost k
local notation "ε₁" => IntervalBits.loss k (width (FreeSet.index k)/3)
local notation "src" => IntervalTriangle.source k
local notation "test" => IntervalTriangle.Table k → ProbComp Bool

noncomputable def gap (c : ix) (F : test) :=
  |score src F - score src (fun X ↦ F (X + spike k c))|

noncomputable def storedGap (F : offer) (y : Y) :=
  |score realView F - translated k F (0,y)|

theorem estimate {a₀ a₁ b₀ b₁ δ : ℝ} (h₀ : |a₀ - b₀| ≤ δ) (h₁ : |a₁ - b₁| ≤ δ) :
    abs (|a₀ - a₁| - |b₀ - b₁|) ≤ δ + δ := by
  refine (abs_abs_sub_abs_le _ _).trans ?_
  rw [show a₀ - a₁ - (b₀ - b₁) = a₀ - b₀ - (a₁ - b₁) by ring]
  exact (abs_sub _ _).trans (add_le_add h₀ h₁)

theorem compare (he : B ≤ v) (F : offer) {i j : D} (hij : i < j) :
    |gap k (Triangle.rank i j hij) (compiled k e F) -
      storedGap k F (clip k (inc i) (inc j))| ≤ ε₀ + ε₀ := by
  simp only [gap,transport,storedGap,translated]
  exact estimate (close k e he F) (close k e he _)

theorem pulse_bound (he : B ≤ v) (F : offer) {i j : D}
    (hij : i < j) (hs : inc i < inc j) :
    storedGap k F (pulse k (inc i) (inc j)) ≤
      gap k (Triangle.rank i j hij) (compiled k e F) + (ε₀ + ε₀ + ε₁) := by
  have hc := abs_le.mp (compare k e he F hij)
  have ht := low_change k F hs
  unfold storedGap at hc ⊢
  rw [← add_assoc]
  refine (abs_sub_le _ _ _).trans (add_le_add ?_ ht)
  linarith only [hc]

end

end FormalProof4FHE.LWE.GSWOneCircular.FirstPair
