import FormalProof4FHE.LWE.GSWOneCircularMaskSupportsCancel

/-! # Counting the middle support patterns for fresh GSW readers -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.MaskSupports
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit hiding combine
open StoredParity.Circuit.Correction hiding fixed
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open IntervalCover (noise)
open DigitSlice (Observers)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FreeSet (aux)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open FreeSet (amount)
open GroupGraph (cell)
open PairDirections (accept)

open MaskCylinders (Change Allowed)

/-! ## Conditions on the sizes of the active row sets -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Rows" => Finset (Fin (dimension k))
local notation "I" => Fin (dimension k)
local notation "V" => Fin (dimension k) → ZMod (modulus k)

def ones (s : Ks) : Rows := Finset.univ.filter (fun i ↦ s i = true)

theorem mem (s : Ks) (i : I) : i ∈ ones k s ↔ s i = true := by simp [ones]

theorem size (s : Ks) :
    CountTails.balance s (fun _ ↦ true) = 2*((ones k s).card:ℤ) - N := by
  have hh : CountTails.hits s (fun _ ↦ true) = (ones k s).card := by
    rw [ones,Finset.card_filter,CountTails.hits]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    cases s i <;> rfl
  simp [CountTails.balance,hh,CountTails.total]

def Outside (h : ℕ) (f : V → ℝ) :=
  ∃ T : Rows,
    (2*T.card+h ≤ N ∧ ∀ i ∉ T, Omit k f i) ∨
    (N+h ≤ 2*T.card ∧ ∀ i ∈ T, Center k f i)

theorem band {h : ℕ} {s : Ks} {f : V → ℝ}
    (hc : CountTails.loss h s (fun _ ↦ true) < 1) (hf : Outside k h f) : Skip k s f := by
  rw [CountTails.loss,size] at hc
  split at hc
  case isFalse => exact (lt_irrefl _ hc).elim
  rename_i hx
  obtain ⟨ha,hb⟩ := abs_lt.mp hx
  obtain ⟨T,ht|ht⟩ := hf
  · left
    have hs : ¬ ones k s ⊆ T := by
      intro hd
      have := Finset.card_le_card hd
      omega
    obtain ⟨i,hi,hu⟩ := Finset.not_subset.mp hs
    exact ⟨i,(mem k s i).mp hi,ht.2 i hu⟩
  right
  have hs : ¬ T ⊆ ones k s := by
    intro hd
    have := Finset.card_le_card hd
    omega
  obtain ⟨i,hi,hu⟩ := Finset.not_subset.mp hs
  exact ⟨i,Bool.eq_false_iff.mpr (mt (mem k s i).mpr hu),ht.2 i hi⟩

def Pattern (t : Ks) (f : V → ℝ) :=
  (∀ i, t i = false → Omit k f i) ∧ ∀ i, t i = true → Center k f i

theorem skip {t s : Ks} {f : V → ℝ} (hne : s ≠ t) (hf : Pattern k t f) : Skip k s f := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  cases hs : s i <;> cases ht : t i <;> simp only [hs,ht,ne_eq,not_true_eq_false] at hi
  · exact .inr ⟨_,hs,hf.2 i ht⟩
  · exact .inl ⟨_,hs,hf.1 i ht⟩

end

/-! ## Allowing arbitrary additional support patterns on a negligible fraction of keys -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "Tr" => HelperEntropy.Observation k
local notation "Y" => Affine.Body k
local notation "I" => Fin (dimension k)
local notation "V" => Fin (dimension k) → ZMod (modulus k)

noncomputable def rate (S : Finset (Ks)) := (S.card:ℝ) / 2^N

noncomputable def loss (S : Finset (Ks)) (h : ℕ) (s : Ks) :=
  CountTails.loss h s (fun _ ↦ true) + if s ∈ S then (1:ℝ) else 0

theorem nonneg (h : ℕ) (s : Ks) : 0 ≤ CountTails.loss h s (fun _ ↦ true) := by
  unfold CountTails.loss
  split <;> norm_num

theorem share {n : ℕ} (S : Finset (Bits n)) :
    (𝔼 s, if s ∈ S then (1:ℝ) else 0) = (S.card:ℝ) / 2^n := by
  rw [Fintype.expect_eq_sum_div_card,Finset.sum_boole]
  simp [Bits]

theorem total_loss {n h p : ℕ} (hh : 0 < h) (hp : 2*n*p ≤ h^2) (S : Finset (Bits n)) :
    (𝔼 s, (CountTails.loss h s (fun _ ↦ true) + if s ∈ S then (1:ℝ) else 0)) ≤
      2*(1/2:ℝ)^p + (S.card:ℝ) / 2^n := by
  rw [Finset.expect_add_distrib]
  have ht := CountTails.tail (J := Fin n) (p := p) hh (by simpa only [Fintype.card_fin] using hp)
    (fun _ ↦ true)
  have heq : (fun a b : Fin n ↦ Classical.propDecidable (a = b)) = instDecidableEqFin n :=
    Subsingleton.elim _ _
  rw [heq] at ht
  exact add_le_add ht (share S).le

def Narrow (D : offer) (u : Y) (h : ℕ) (ε : ℝ) :=
  ∃ S : Finset (Ks), rate k S ≤ ε ∧
    ∀ X : Tr, ∃ (α : Type) (T : Finset α) (f : α → V → ℝ),
      (∀ z, |accept k D (X+raw k u z) - ∑ t ∈ T, f t z| ≤ ε) ∧
      ∀ t ∈ T, Outside k h (f t) ∨ ∃ r ∈ S, Pattern k r (f t)

theorem narrow {D : offer} {i j : I} {h p : ℕ} {ε : ℝ} (he : 0 ≤ ε)
    (hh : 0 < h) (hp : 2*N*p ≤ h^2) (hn : Narrow k D (cell k i j) h ε) :
    Change k D {i,j} (cell k i j) (2*(2*(1/2:ℝ)^p+ε+ε)) := by
  obtain ⟨S,hs,ht⟩ := hn
  have hb (s : Ks) : 0 ≤ loss k S h s :=
    add_nonneg (nonneg k h s) (by split <;> norm_num)
  refine change k (c := fun s ↦ loss k S h s + ε) (fun s ↦ add_nonneg (hb s) he) ?_ ?_
  · rw [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty]
    exact add_le_add ((total_loss hh hp S).trans (add_le_add le_rfl hs)) le_rfl
  intro s _ _ hc X
  obtain ⟨α,T,f,hf,ha⟩ := ht X
  refine ⟨α,T,f,fun z ↦ (hf z).trans (le_add_of_nonneg_left (hb s)),fun t hu ↦ ?_⟩
  have hc' : loss k S h s < 1 := lt_of_le_of_lt (le_add_of_nonneg_right he) hc
  unfold loss at hc'
  have hne : s ∉ S := by
    intro hm
    rw [ite_eq_left hm] at hc'
    linarith [nonneg k h s]
  rw [ite_eq_right hne,add_zero] at hc'
  rcases ha t hu with h|⟨r,hr,hm⟩
  · exact band k hc' h
  exact skip k (fun heq ↦ hne (heq.symm ▸ hr)) hm

end

/-! ## Security for expansions away from the central range of support sizes -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "offer" => ViewObserver k
local notation "K" => (k+1)
local notation "m" => amount k
local notation "pairs" => Fin (dimension k) × Fin (dimension k)
local notation "Links" => Finset (Fin (dimension k) × Fin (dimension k))
local notation "w" => width (FreeSet.index k)

def margin := Nat.sqrt (2*N*w)+1

theorem room : 2*N*w ≤ (margin k)^2 := (Nat.lt_succ_sqrt' _).le

def Approx (D : offer) (ε : ℝ) :=
  ∃ B : Links, B.card*m^2 ≤ K^10 ∧
    ∀ p : pairs, p.1 ≠ p.2 → p ∉ B → Narrow k D (cell k p.1 p.2) (margin k) ε

theorem allowed {D : offer} {ε : ℝ} (he : 0 ≤ ε) (h : Approx k D ε) :
    Allowed k D (2*(2*(1/2:ℝ)^w+ε+ε)) := by
  obtain ⟨B,hb,hp⟩ := h
  exact ⟨B,hb,fun p hn ht ↦ narrow k he (Nat.succ_pos _) (room k) (hp p hn ht)⟩

end

theorem approximate (hl : OuterLWE.Secure FreeSet.index aux)
    (P : Polynomial ℕ) (F : Observers) (hf : Small F P) {ε : ℕ → ℝ}
    (he : negligible (fun i ↦ ENNReal.ofReal (ε i)))
    (h : ∀ᶠ i in atTop, 0 ≤ ε i ∧ Approx i (F i) (ε i)) : DigitSlice.Secure noise F := by
  refine MaskCylinders.secure hl P F hf
    (ε := fun i ↦ 2*(2*(1/2:ℝ)^width (FreeSet.index i)+ε i+ε i)) ?_ ?_
  · have hr := negligible_ofReal_add (negligible_ofReal_add
      (negligible_ofReal_add FreeSet.decay FreeSet.decay) he) he
    simpa only [two_mul] using negligible_ofReal_add hr hr
  filter_upwards [h] with i hi
  have he' := hi.1
  exact ⟨by positivity,allowed i hi.1 hi.2⟩

theorem family (hl : OuterLWE.Secure FreeSet.index aux) :
    Operational.Reusable noise ∧
      ∀ (P : Polynomial ℕ) (F : Observers), Small F P →
        (∀ᶠ i in atTop, Approx i (F i) 0) → DigitSlice.Secure noise F := by
  refine ⟨Operational.interval_correct,fun P F hf h ↦ ?_⟩
  refine approximate hl P F hf (ε := fun _ ↦ 0) ?_ (h.mono fun i hi ↦ ⟨le_rfl,hi⟩)
  simp only [ENNReal.ofReal_zero]
  exact negligible_zero

end FormalProof4FHE.LWE.GSWOneCircular.MaskSupports
