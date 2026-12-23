import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftCycleBitDistribution

/-! # A quantitative lower bound on approximation error for successful families -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open scoped Classical

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "K" => real (native k) N (publicSamples k) (fresh k)
local notation "U" => ideal (native k) N (publicSamples k)
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)

open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
local notation "AType" => Mask k
local notation "Z" => zero (native k) N (publicSamples k) (fresh k)
local notation "noise" => ProbComp.sampleIID M (fresh k)

open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval)
local notation "Q" => StoredParity.signal (native k) (publicSamples k)
local notation "R" => ZMod (modulus k)
local notation "W" => (2 : ZMod (modulus k)) ^ cutoff k


local notation "E" => allBits k
local notation "sig" => Triangle.signal (q := modulus k) 0
local notation "V" => Vertices k
local notation "Piv" => Edges k

local notation "I" => Fin (dimension k)
local notation "entry" => Orbit.scalar (allBits k)

local notation "J" => Triangle.Index (dimension k)


attribute [local instance] dim_ne
local notation "T" => direction k
local notation "nSq" => (dimension k * dimension k : ℕ)

open IntervalCover.Circuit IntervalCover.Circuit.Gates.Validation
open IntervalCover.Circuit.Gates.Decode
variable (D : ViewObserver k)

local notation "μ" => path (direction k) (duration.eval k)
variable (i : Fin (dimension k)) (idx : ∀ j, Fin (dimension j)) (O : ∀ j, ViewObserver j)
    (hl : Hard dimension) (B : Polynomial ℕ) (ho : Small O B)

variable (m : ℕ)
local notation "Arr" => Fin m → Edges k
local notation "ν" => ProbComp.sampleIID m μ

variable (r : ℕ)
local notation "X" => Sample k
local notation "Y" => Edges k
local notation "𝒯" => target k
local notation "LeftFn" => Sample k → Edges k → Fin r → ℝ
local notation "RightFn" => Edges k → Fin r → ℝ

open Tangent.Clique.Direct.Flip.Original (size size_eq)

variable (f : Guess k) (S : Finset (Fin (dimension k)))


open Filter

variable (d : ℕ) (F : ∀ j, Guess j)
    (hf : ∀ j i, Builds (wires j) {fun v ↦ F j v i} (B.eval j)) (P : Polynomial ℕ)

noncomputable def lossPoly : Polynomial ℕ :=
  let L := lengthPoly d P
  (Polynomial.X + 1)^d * (L * Polynomial.C (d+d)) * (size * (L * L))

theorem loss_eval : (lossPoly d P).eval k = price k ((lengthPoly d P).eval k) d := by
  simp only [lossPoly,price,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_add,
    Polynomial.eval_X,Polynomial.eval_one,Polynomial.eval_C,size_eq]

def FitsMany (ε : ℝ) : Prop :=
  ∃ s : Finset I, 2*k ≤ s.card ∧ ∀ j ∈ s, MeanFit k r f ε j

include hl hf in
theorem necessary_error :
    ∀ᶠ j in atTop, largeWin j (F j) d →
      ∀ ε : ℝ, 0 ≤ ε → FitsMany j (P.eval j) (F j) ε →
        1 < 2 * (((lossPoly d P).eval j : ℕ):ℝ) * ε := by
  have hu := eventually_small (scaled (Polynomial.C 2) (array_rare hl B d F hf P))
  filter_upwards [hu] with j hj
  intro h ε hp hm
  obtain ⟨s,hs,he⟩ := hm
  have ht : 2 ≤ (lengthPoly d P).eval j := by
    rw [length_eval]
    have : 0 < (P.eval j + 1)^(d+d) := by positivity
    omega
  have hc := mean_bound j _ _ _ _ d ht hs ε hp he
  rw [loss_eval]
  simp only [Polynomial.eval_C,Nat.cast_ofNat,onLarge,ite_eq_left h] at hj
  linarith only [hc,hj]

include hl hf in
theorem mean_secure (ε : ℕ → ℝ) (hp : ∀ j, 0 ≤ ε j)
    (he : negligible (fun j ↦ ENNReal.ofReal (ε j)))
    (hs : ∀ᶠ j in atTop, FitsMany j (P.eval j) (F j) (ε j)) :
    negligible (fun j ↦ ENNReal.ofReal (wins j (F j))) := by
  by_contra hn
  obtain ⟨l,hh⟩ := frequently_large F hn
  have hu := eventually_small (scaled (Polynomial.C 2 * lossPoly l P) he)
  obtain ⟨j,hj,ha,hb,hc⟩ :=
    (hh.and_eventually (hs.and (hu.and (necessary_error hl B l F hf P)))).exists
  simp only [Polynomial.eval_mul,Polynomial.eval_C,Nat.cast_mul,Nat.cast_ofNat] at hb
  exact hb.not_ge (hc hj _ (hp _) ha).le

def Resists : Prop :=
  ∃ l : ℕ, (∃ᶠ j in atTop, largeWin j (F j) l ∧
    3 * tolerance j l < Rows.kernelScore j (F j)) ∧
    ∀ P' : Polynomial ℕ, ∀ᶠ j in atTop, largeWin j (F j) l →
      ∀ ε : ℝ, 0 ≤ ε → FitsMany j (P'.eval j) (F j) ε →
        1 < 2 * (((lossPoly l P').eval j : ℕ):ℝ) * ε

theorem resists_not_negligible (h : Resists F) :
    ¬negligible (fun j ↦ ENNReal.ofReal (wins j (F j))) := by
  intro hn
  obtain ⟨l,hh,_⟩ := h
  obtain ⟨j,⟨hj,_⟩,hu⟩ := (hh.and_eventually
    (eventually_small (scaled ((Polynomial.X+1)^l) hn))).exists
  simp only [Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one,
    Nat.cast_pow,Nat.cast_add,Nat.cast_one] at hu
  have hv := mul_lt_mul_of_pos_left hj (by positivity : 0 < ((j:ℝ)+1)^l)
  unfold tolerance at hv
  rw [mul_left_comm,mul_div_cancel₀ _ (by positivity)] at hv
  have hp : (1:ℝ) ≤ l.factorial := by exact_mod_cast Nat.factorial_pos l
  linarith

include hl in
theorem robust_reduction :
    Circular ↔ ∀ (B' : Polynomial ℕ) (G : ∀ j, Guess j),
      (∀ j i, Builds (wires j) {fun v ↦ G j v i} (B'.eval j)) →
      ¬Resists G := by
  rw [circular_iff_oneWay hl]
  constructor
  · exact fun hc b g hg h ↦ resists_not_negligible g h (hc b g hg)
  intro h b g hg
  by_contra hn
  obtain ⟨l,he⟩ := frequently_large g hn
  refine h b g hg ⟨l,?_,necessary_error hl b l g hg⟩
  apply (he.and_eventually (eventually_ge_atTop 3)).mono
  rintro j ⟨hj,hk⟩
  rw [← Rows.kernel_score]
  exact ⟨hj,lt_of_lt_of_le hj (Rows.comparison j hk g).1⟩

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
