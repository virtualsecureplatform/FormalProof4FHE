import FormalProof4FHE.LWE.GSWOneCircularResponseOrderAverages

/-! # Orders and tests for averaging response digits -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ResponseOrder
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction hiding mass
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW

open DigitSlice (avg)
open IntervalBits (out)

open DigitErase (Limited Controlled part)

/-! ## Removing response digits in a chosen order -/

section

variable (k : ℕ)
local notation "M" => count k
local notation "W" => width k
local notation "offer" => ViewObserver k
local notation "R" => ZMod (modulus k)
local notation "Col" => Fin (count k)
local notation "Fun" => HelperEntropy.Observation k → ℝ
local notation "price" h:arg => (1/2:ℝ)^h
local notation "adv" => advantage (native k) (dimension k) (publicSamples k)
local notation "plan" => Fin (count k) → ℕ
local notation "stepAt" d:arg c:arg j:arg => Function.update d c j
local notation "rule" => (Fin (count k) → ℕ) → Fin (count k) → ℕ → Prop

/-- Each move drops the highest remaining digit of a single
response. The rule can depend on the entire current vector of
widths, including the widths of previously processed columns. -/
inductive Route (B : rule) : (plan) → (plan) → Prop
  | done (d : plan) : Route B d d
  | next {d e : plan} {c : Col} {j : ℕ} :
      d c = j+1 → B d c j → Route B (stepAt d c j) e → Route B d e

theorem later {B : rule} {d e f : plan} (hd : Route k B d e) (he : Route k B e f) :
    Route k B d f := by
  induction hd with
  | done => exact he
  | next ht hb _ ih => exact .next ht hb (ih he)

theorem stronger {B C : rule} {d e : plan} (hd : Route k B d e)
    (hb : ∀ r c j, r c = j+1 → B r c j → C r c j) : Route k C d e := by
  induction hd with
  | done => exact .done _
  | next ht hv _ ih => exact .next ht (hb _ _ _ ht hv) ih

def HasStep (B : rule) (d e : plan) :=
  ∀ r : plan, e ≤ r → r ≤ d → r ≠ e →
    ∃ c j, r c = j+1 ∧ e c ≤ j ∧ B r c j

theorem path {B : rule} {d e : plan} (hle : e ≤ d) (hb : HasStep k B d e) :
    Route k B d e := by
  suffices ∀ n, ∀ r : plan, cost k r ≤ n → e ≤ r → r ≤ d → Route k B r e from
    this _ _ le_rfl hle le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro r hr he hd
    by_cases ht : r = e
    · subst r
      exact .done _
    obtain ⟨c,j,hc,hj,hv⟩ := hb r he hd ht
    refine .next hc hv (ih (cost k (stepAt r c j)) ?_ _ le_rfl ?_ ?_)
    · rw [cost_step k r c j hc] at hr
      omega
    · intro t
      by_cases h : t = c
      · simpa [h] using hj
      simpa [h] using he t
    intro t
    by_cases h : t = c
    · subst t
      rw [Function.update_self]
      exact le_trans (by omega : j ≤ r c) (hd c)
    simpa [h] using hd t

def Charged (F : Fun) (h : ℕ) (d : plan) (c : Col) (j : ℕ) :=
  Controlled k (part k c j (smooth k F d)) c j h

theorem limit {F : Fun} {d e : plan} {h : ℕ} (hr : Route k (Charged k F h) d e) :
    Limited k (smooth k F d - smooth k F e) (cost k d * price h) := by
  induction hr with
  | done =>
    rw [sub_self]
    exact DigitErase.mono k (DigitErase.zero k) (by positivity)
  | @next d e c j hd hc _ ih =>
    have hu : Limited k (smooth k F d - smooth k F (stepAt d c j)) (price h) := by
      rw [step_eq k F d c j hd]
      exact DigitErase.of_control k hc
    rw [cost_step k d c j hd,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact DigitErase.triangle k hu ih

theorem full {F : Fun} {e : plan} {h : ℕ} (hr : Route k (Charged k F h) (fun _ ↦ W) e) :
    Limited k (F - smooth k F e) (↑(M*W) * price h) := by
  simpa only [cost_start,start] using limit k hr

theorem finite (D : offer) (χ : ProbComp R) {h : ℕ}
    (hr : Route k (Charged k (out k D) h) (fun _ ↦ W) (stop k)) :
    adv χ D ≤ (↑(M*W):ℝ) * price h + (↑(M*W):ℝ) * price h :=
  DigitErase.security k (complete k _ le_rfl) (full k hr) χ

end

/-! ## Checking a step on the signed change in acceptance -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "W" => width k
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "Y" => Affine.Body k
local notation "R" => ZMod (modulus k)
local notation "Col" => Fin (count k)
local notation "Fun" => HelperEntropy.Observation k → ℝ
local notation "Mask" => PlantedMasks.Mask k
local notation "Masks" => Bits (dimension k) → PlantedMasks.Mask k
local notation "plan" => Fin (count k) → ℕ
local notation "stepAt" d:arg c:arg j:arg => Function.update d c j

def ByRank (F : Fun) (h : ℕ) (d : plan) (c : Col) (j : ℕ) :=
  DigitErase.Rank k (smooth k F d - smooth k F (stepAt d c j)) c j h

theorem wash_rank {F : Fun} (hu : ∀ X, |F X| ≤ 1) {h : ℕ} {d : plan} {c : Col} {j : ℕ}
    (hd : d c = j+1) (hr : ByRank k F h d c j) : Charged k F h d c j := by
  unfold ByRank at hr
  rw [step_eq k F d c j hd] at hr
  refine DigitErase.via_rank k ?_ (DigitErase.changes k _ _ _) hr
  intro X
  have he (z : R) :
      |avg k (j+1) (DigitErase.runAt k (smooth k F d) c X) z| ≤ 1 :=
    (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun a _ ↦
      (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun u _ ↦ hu _))
  rw [DigitErase.at_part,DigitSlice.layer_half,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
    ((abs_sub _ _).trans ((add_le_add (he _) (he _)).trans (by norm_num)))

theorem ranked {D : offer} {h : ℕ} {d e : plan}
    (hr : Route k (ByRank k (out k D) h) d e) :
    Route k (Charged k (out k D) h) d e :=
  stronger k hr (fun _ _ _ he hv ↦ wash_rank k (DigitSlice.unit k D) he hv)

/-- A summary suffices only for the difference at this step. The
code may use every mask digit except the varied bits as parameters. -/
def Compress (F : Fun) (h : ℕ) (d : plan) (c : Col) (j : ℕ) :=
  ∃ b, b + 2*h ≤ N ∧
    ∀ A : Masks, BitPlane.Varies k c j A → ∃ (code : Ks → Bits b) (f : Bits b → Y → ℝ),
      ∀ x y, smooth k F d (A x,y) - smooth k F (stepAt d c j) (A x,y) = f (code x) y

theorem compress {F : Fun} {h : ℕ} {d : plan} {c : Col} {j : ℕ} (hj : j < W)
    (hc : Compress k F h d c j) : ByRank k F h d c j := by
  obtain ⟨b,hb,he⟩ := hc
  refine ⟨b,hb,fun v ↦ Finset.expect_le Finset.univ_nonempty fun A _ ↦
    Finset.expect_le Finset.univ_nonempty fun u _ ↦ ?_⟩
  obtain ⟨code,f,hf⟩ := he _ (BitPlane.varies k c hj A u)
  have hh : (Fintype.card (Bits b) : ℝ) = 2^b := by simp
  have heq : DigitErase.rect k (smooth k F d - smooth k F (stepAt d c j)) c j v A u =
      fun s x ↦ f (code x) (binaryEmbed s ᵥ* A + v s) := by
    funext s x
    exact hf x _
  rw [heq]
  exact le_trans (Nat.cast_le.mpr (BitPlane.rank_cost
    (fun s a ↦ f a (binaryEmbed s ᵥ* A + v s)) code)) hh.le

def Interactive (F : Fun) (h : ℕ) (d : plan) (c : Col) (j : ℕ) :=
  ∃ b, b + 2*h ≤ N ∧
    ∀ A : Masks, BitPlane.Varies k c j A →
      NativeSparse.Random 1 b (fun (y : Y) x ↦
        smooth k F d (A x,y) - smooth k F (stepAt d c j) (A x,y))

theorem interactive {F : Fun} {h : ℕ} {d : plan} {c : Col} {j : ℕ}
    (hd : d c = j+1) (hj : j < W) (hc : Interactive k F h d c j) : Charged k F h d c j := by
  obtain ⟨b,hb,he⟩ := hc
  refine DigitErase.via_energy k (DigitErase.changes k _ _ _) hj hb ?_
  intro A ha y
  rw [← step_eq k F d c j hd]
  exact NativeDiagonal.random_energy ((he A ha).pull y id)

end

end FormalProof4FHE.LWE.GSWOneCircular.ResponseOrder
