import FormalProof4FHE.LWE.GSWOneCircularWordSwapBatch

/-! # Exposing unordered mask pairs and testing their order -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.WordSwap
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

open NativeWord (column vector bottom bottom_rep Accurate)
open NativeParity (accept)
open NativeCube (Dual Room Representative Tree tree_dual)
open NativeBias (correlated independentMean)
open NativePublic (run bump front)
open HelperEntropy (exchange)

/-! ## Keeping the values and choosing questions about the order -/

section

variable {n m u q r b k w : ℕ}
local notation "Pos" => Fin m
local notation "Raw" => BatchTranscript (ZMod q) n m
local notation "Test" => BatchTranscript (ZMod q) n m → ProbComp Bool
local notation "Tickets" => Bits u

variable {l : ℕ}
local notation "Pool" => Fin l × Bool ↪ Fin n
local notation "SmallKey" => Bits l

/-- Every response is public. At column j each chosen pair is
available as an unordered pair of words. All other masks are public. -/
def Shares (j : Pos) (P : Pool) (A B : Raw) :=
  A.2 = B.2 ∧
  (∀ y c, (c = j → ∀ p, y ≠ P p) → A.1 y c = B.1 y c) ∧
  ∀ i, (∀ y, A.1 (P (i,y)) j = B.1 (P (i,y)) j) ∨
    (∀ y, A.1 (P (i,y)) j = B.1 (P (i,!y)) j)

def order (j : Pos) (P : Pool) (A : Raw) : SmallKey :=
  fun i ↦ decide ((A.1 (P (i,false)) j).val < (A.1 (P (i,true)) j).val)

variable {j : Fin m} {P : Fin l × Bool ↪ Fin n} {a : Fin u ↪ Fin l}
variable {p : Bits u} {X : Bits u → BatchTranscript (ZMod q) n m}

local notation "switch" => Swaps j (side P a p) (side P a (opposite p)) X

theorem unchanged (h : switch) (i : Fin l) (hi : ¬ ∃ y, a y = i)
    (t : Bool) (x y : Tickets) :
    (X x).1 (P (i,t)) j = (X y).1 (P (i,t)) j := by
  apply h.2.1
  intro y _
  constructor <;> intro he <;> apply hi <;>
    exact ⟨y,(Prod.mk.inj (P.injective he)).1.symm⟩

theorem ordered (h : switch) (i : Fin u) (x y : Tickets) (he : x i = y i) (t : Bool) :
    (X x).1 (P (a i,t)) j = (X y).1 (P (a i,t)) j := by
  obtain ⟨v,w,hv⟩ := h.2.2 i
  by_cases ht : t = p i
  · subst t
    rw [← side_apply,(hv x).1,(hv y).1,he]
  have ho : t = opposite p i := by
    cases t <;> cases hp : p i <;> simp [opposite,hp] at ht ⊢
  rw [ho,← side_apply,(hv x).2,(hv y).2,he]

theorem shared (h : switch) (x y : Tickets) : Shares j P (X x) (X y) := by
  refine ⟨h.1 x y,?_,?_⟩
  · intro z c hz
    exact h.2.1 z c (fun i hc ↦ ⟨hz hc _,hz hc _⟩) x y
  intro i
  by_cases hi : ∃ v, a v = i
  · obtain ⟨v,rfl⟩ := hi
    by_cases he : x v = y v
    · exact Or.inl (ordered h v x y he)
    right
    obtain ⟨b,c,hc⟩ := h.2.2 v
    have hx := hc x
    have hy := hc y
    simp only [side_apply,opposite] at hx hy
    intro t
    cases t <;> cases hp : p v <;> cases ha : x v <;> cases hb : y v <;>
      simp [hp,ha,hb] at he hx hy ⊢ <;> grind
  exact Or.inl (fun t ↦ unchanged h i hi t x y)

theorem wiring (h : switch) : BooleanRestriction.Wiring (fun x ↦ order j P (X x)) := by
  intro i
  by_cases hi : ∃ v, a v = i
  · obtain ⟨v,rfl⟩ := hi
    apply BooleanRestriction.unary _ v
    intro x y he
    simp only [order,ordered h v x y he false,ordered h v x y he true]
  let y := fun _ : Fin u ↦ false
  have he (x : Tickets) : order j P (X x) i = order j P (X y) i := by
    unfold order
    rw [unchanged h i hi false x y,unchanged h i hi true x y]
  rw [show (fun x ↦ order j P (X x) i) = fun _ : Tickets ↦ order j P (X y) i from funext he]
  exact .const _

/-- The adaptive polynomial questions and randomization may be chosen
after seeing all of the shared inputs. -/
def Questions (r b : ℕ) (j : Pos) (P : Pool) (F : Test) :=
  ∀ A, ∃ J : SmallKey → ℝ, NativeWord.Systems r b J ∧
    ∀ B, Shares j P A B → accept F B = J (order j P B)

theorem questions_bound (u : ℕ) (F : Test) (h : Questions r b j P F) :
    Bound u r (2*b) P j F := by
  intro a p X hx
  obtain ⟨J,hJ,he⟩ := h (X (fun _ ↦ false))
  have hf (x) := he _ (shared hx (fun _ ↦ false) x)
  simp_rw [hf]
  exact NativeWord.systems_bound hJ (wiring hx)

theorem invariant (F : Test) (r b : ℕ)
    (h : ∀ A B, Shares j P A B → accept F A = accept F B) :
    Questions r b j P F := by
  intro A
  refine ⟨fun _ ↦ accept F A,.leaf _ _ ?_,fun B hb ↦ (h A B hb).symm⟩
  unfold NativeParity.accept
  rw [abs_of_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simp)

end

/-! ## Unconditional security of the original key with shared unordered mask values -/

section

variable (k : ℕ)
local notation "M" => count k
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "mark" => stamp (native k) (publicSamples k)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open NativePublic (run)
local notation "R" => wideRadius k
local notation "t" => retries k

local notation "rawTest" D:arg => liftObserver (native k) (dimension k) (publicSamples k) D
local notation "Hfee" => (1/2:ℝ)^k
local notation "Tfee" => NativeHints.penalty k
open NativeCube (Dual Room Representative Tree tree_dual)
open NativeParity (Slice Control selectRow conditional advantage_le control_of_offset)
open HelperEntropy (displacement)

local notation "Col" => Fin (count k)
local notation "Pool" l:arg => Fin l × Bool ↪ Fin (dimension k)

/-- Number of pairs required per control column at degree r and depth b. -/
def pairs (r b : ℕ) := 3 * (4^(r+1)*(2*(k+1) + 2*b + k + 1) + k)

def Reads (r b : ℕ) (D : offer) :=
  ∃ (l : ℕ) (P : Col → (Pool l)), pairs k r b ≤ l ∧
    ∀ j, Control k j → Questions r b j (P j) (rawTest D)

def Unordered (D : offer) :=
  ∃ (l : ℕ) (P : Col → (Pool l)), pairs k 0 0 ≤ l ∧
    ∀ j, Control k j → ∀ A B, Shares j (P j) A B →
      accept (rawTest D) A = accept (rawTest D) B

theorem unordered_reads (D : offer) (h : Unordered k D) : Reads k 0 0 D := by
  obtain ⟨l,P,hl,hP⟩ := h
  exact ⟨l,P,hl,fun j hj ↦ invariant _ _ _ (hP j hj)⟩

noncomputable def error := (M:ℝ)*(2*(Tfee + Hfee)) + (M:ℝ)*Hfee

theorem enough (r : ℕ) : ∀ᶠ i in atTop, r+1 ≤ cutoff i := by
  filter_upwards [eventually_ge_atTop (r+2)] with i hi
  change r+1 ≤ (i+1)^2 - 2*(i+1)
  exact Nat.le_sub_of_add_le (by nlinarith)

theorem split (h : 1 ≤ cutoff k) :
    modulus k = 2^(2*(k+1)) * 2^(cutoff k-1+1) := by
  rw [Nat.sub_add_cancel h,← pow_add]
  unfold modulus
  change (2:ℕ)^((k+1)^2) = 2^(2*(k+1)+((k+1)^2-2*(k+1)))
  congr 1
  change 1 ≤ (k+1)^2 - 2*(k+1) at h
  omega

theorem finite {r b l : ℕ} (h : r+1 ≤ cutoff k) (hl : pairs k r b ≤ l)
    (D : Ks → offer) (P : Col → (Pool l))
    (hp : ∀ s j, Control k j → Questions r b j (P j) (rawTest (D s))) :
    conditional k D ≤ error k := by
  have hr : Room (4^(r+1)*(2*(k+1)+2*b+k+1)) (r+1) (2*(k+1)) (2*b) k := by
    rw [NativeCube.Room,← mul_pow,show (2:ℕ)*2=4 by decide]
  have ht : 1 ≤ cutoff k := by omega
  have hb : 2^(cutoff k-1+1) ≤ GSWOneCircular.weight k := by
    rw [Nat.sub_add_cancel ht]
    exact le_rfl
  refine averaged R t (split k ht) (by omega : r ≤ cutoff k-1) hr hb
    P hl mark (fun s ↦ rawTest (D s)) ?_
  exact fun s j hj ↦ questions_bound _ _ (hp s j (control_of_offset k s j hj))

theorem error_small : negligible (fun i ↦ ENNReal.ofReal (error i)) := by
  have ht := DiscreteGaussianTail.half_pow_negligible
  have hu := negligible_ofReal_add NativeHints.penalty_small ht
  have hh := scaled rowPolynomial (negligible_ofReal_add hu hu)
  simpa only [error,rowPolynomial_eval,← two_mul] using
    negligible_ofReal_add hh (scaled rowPolynomial ht)

theorem original (D : ∀ i, ViewObserver i)
    (hd : ∀ᶠ i in atTop, ∃ r b, r+1 ≤ cutoff i ∧ Reads i r b (D i)) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (D i))) := by
  refine negligible_of_eventuallyLE ?_ error_small
  filter_upwards [hd] with i hi
  obtain ⟨r,b,hr,l,P,hl,hP⟩ := hi
  exact ENNReal.ofReal_le_ofReal ((NativeParity.advantage_le i (D i)).trans
    (finite i hr hl _ P (fun _ ↦ hP)))

theorem fixed_degree (D : ∀ i, ViewObserver i) (r : ℕ)
    (hd : ∀ᶠ i in atTop, ∃ b, Reads i r b (D i)) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (D i))) := by
  refine original D ?_
  filter_upwards [hd,enough r] with i hi hh
  obtain ⟨b,hb⟩ := hi
  exact ⟨r,b,hh,hb⟩

theorem unordered (D : ∀ i, ViewObserver i)
    (hd : ∀ᶠ i in atTop, Unordered i (D i)) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (D i))) := by
  apply fixed_degree D 0
  exact hd.mono fun i hi ↦ ⟨0,unordered_reads i _ hi⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.WordSwap
