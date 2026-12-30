import FormalProof4FHE.LWE.GSWOneCircularLevelBitDistribution

/-! # Average signed phase and second moment for one independent bit -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.LevelBit
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction hiding fixed
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW

open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open TFHE.NoiseBounds
open IntervalCover (noise)
open FreeSet (aux rounds)
open ActiveSet (Full)
open Tangent.Clique.Direct.Reorder.Block.Fixed Extrapolate
open PhaseBatch (phase)

open OnePairPhase (Cost change)

open UniversalShuffle (integrate)

open ShiftSecret (move)

/-! ## Boolean gate counts for changing and restoring a secret -/

section
variable (k z : ℕ)
local notation "W" => width k
local notation "w" => width (FreeSet.index k)
local notation "p" => modulus (FreeSet.index k)
local notation "d" => aux k
local notation "n" => Nat.choose (aux k) 2
local notation "Ks" => Bits (aux k)
local notation "Tr" => IntervalTriangle.Table k
local notation "S" => IntervalTriangle.signals k
local notation "I" => Fin (aux k)
local notation "R" => ZMod (modulus (FreeSet.index k))
local notation "Map" => IntervalTriangle.Table k → (Fin (aux k) → ZMod (modulus (FreeSet.index k))) ×
  ZMod (modulus (FreeSet.index k))
local notation "T" => Finset (Fin (Nat.choose (aux k) 2))
local notation "Tape" => Bits (aux k) × Bool
local notation "Flip" => Bits (aux k) → Bool → IntervalTriangle.Table k

noncomputable def before (P : Polynomial ℕ) := BinaryGate.work (ShiftSecret.budget P)

theorem start (i j : I) (U : T) (u : Tape) {V : Map} (P : Polynomial ℕ)
    (hv : Cost k V (P.eval k)) :
    Cost k (fun X ↦ V (prepare k i j U u X)) ((before P).eval k) := by
  have hp : p = 2^w := by unfold modulus; rfl
  have h : Builds S (pull (move u.1) S) (ShiftSecret.gates d n w) :=
    bundle (ShiftSecret.cost u.1)
  have hv' := LevelResample.compose k h hv
  have hh := LevelResample.compose k (BinaryGate.into hp (tweak k i j U u.2)) hv'
  have he : (d+1)*n*w*adder w + (ShiftSecret.gates d n w + P.eval k) ≤ (before P).eval k := by
    refine (Nat.add_le_add_left (ShiftSecret.price k P) _).trans ?_
    exact (le_trans (Nat.le_add_right _ (adder w + scaleCost w))
      (by rw [← add_assoc]; exact BinaryGate.budget k _))
  exact ⟨fun a ↦ (hh.1 a).budget he,hh.2.budget he⟩

def back (size r : ℕ) := (size+1)*(r+adder w)+scaleCost w

theorem undo (r : Ks) {V : Map} {m : ℕ} (hv : Cost k V m) :
    Cost k (fun X ↦ restore k r (V X)) (back k d m) := by
  have hp : p = 2^w := by unfold modulus; rfl
  constructor
  · intro i
    change Has S w (fun X ↦ SignedError.act (r i) ((V X).1 i)) _
    unfold back
    rw [Nat.succ_mul]
    cases r i
    · exact (hv.1 i).budget (by omega)
    exact (negate hp (hv.1 i)).budget (by omega)
  let G := fun (i : I) (X : Tr) ↦ (binaryEmbed r i:R)*(V X).1 i
  have hg : ∀ i, Has S w (G i) m := by
    intro i
    unfold G binaryEmbed
    cases r i
    · simpa using! (constant («S» := S) («w» := w) (0:R)).budget (Nat.zero_le m)
    simpa using! hv.1 i
  have hs := sum hp G hg Finset.univ
  rw [Finset.card_univ,Fintype.card_fin] at hs
  change Has S w (fun X ↦ (V X).2 - binaryEmbed r ⬝ᵥ (V X).1) _
  simp only [sub_eq_add_neg]
  exact (plus hp hv.2 (negate hp hs)).budget (by unfold back; rw [Nat.succ_mul]; omega)

noncomputable def work (P : Polynomial ℕ) :=
  let t := (Polynomial.X+1)^2
  let a := t*(4*t+2)
  (Tangent.Clique.Direct.Flip.Original.size+1)*(before P+a)+t*(2*a)+t*(2*a)

theorem budget (P : Polynomial ℕ) :
    back k d ((before P).eval k) + scaleCost w ≤ (work P).eval k := by
  have he : (work P).eval k =
      (dimension k+1)*((before P).eval k+adder W)+scaleCost W+scaleCost W := by
    simp only [work,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_pow,Polynomial.eval_X,
      Polynomial.eval_one,Polynomial.eval_ofNat,Tangent.Clique.Direct.Flip.Original.size_eq]
    rfl
  rw [he]
  have := IntervalTriangle.room k
  have := (IntervalTriangle.widths k).2.2
  unfold back scaleCost adder
  gcongr

theorem gates (i j : I) (U : T) (u : Tape) {V : Map} (P : Polynomial ℕ)
    (hv : Cost k V (P.eval k)) :
    Cost k (compile k i j U u V) ((work P).eval k) := by
  have hp : p = 2^w := by unfold modulus; rfl
  have he := undo k u.1 (start k i j U u P hv)
  unfold compile signed
  by_cases hu : u.2 = true
  · simp only [hu,↓reduceIte]
    exact ⟨fun a ↦ (negate hp (he.1 a)).budget (budget k P),(negate hp he.2).budget (budget k P)⟩
  simp only [hu]
  have hb := (Nat.le_add_right _ _).trans (budget k P)
  exact ⟨fun a ↦ (he.1 a).budget hb,he.2.budget hb⟩

end

/-! ## Stored security from average moments for an independent encrypted bit -/

section
variable (k z : ℕ)
local notation "p" => modulus (FreeSet.index k)
local notation "Ks" => Bits (aux k)
local notation "Tr" => IntervalTriangle.Table k
local notation "I" => Fin (aux k)
local notation "R" => ZMod (modulus (FreeSet.index k))
local notation "Map" => IntervalTriangle.Table k → (Fin (aux k) → ZMod (modulus (FreeSet.index k))) ×
  ZMod (modulus (FreeSet.index k))
local notation "φ" => BinaryGate.phase k
local notation "α₀" => 2^(width (FreeSet.index k)-6*z)
local notation "T" => Finset (Fin (Nat.choose (aux k) 2))
local notation "Tape" => Bits (aux k) × Bool

variable {A : Type} [Fintype A] (μ : ProbComp A)
  (f : Bits (aux k) → Bool → IntervalTriangle.Table k → A → ℤ)

theorem signal_sq (U : T) : (signal k μ f U)^2 ≤ energy k μ f U := by
  unfold signal energy experiment
  refine (Tangent.mean_square _).trans (Finset.expect_le_expect fun s _ ↦ ?_)
  refine (Tangent.mean_square _).trans (Finset.expect_le_expect fun b _ ↦ ?_)
  refine (NativeOrbit.mean_square _ _).trans (integrate _ fun X ↦ ?_)
  refine (NativeOrbit.mean_square _ _).trans (integrate _ fun a ↦ ?_)
  cases b <;> simp [LevelAmplitude.sign]

/-- The input encrypts an independent uniform bit at half the modulus.
Only the proof uses the integer lift of the returned phase. -/
def Weak (r : ℕ) :=
  ∃ (U : T) (Y : Type) (_ : Fintype Y) (ν : ProbComp Y) (V : Y → Map)
    (e : Ks → Bool → Tr → Y → ℤ),
    (∀ a, Cost k (V a) r) ∧
    (∀ s b X a, φ s (V a X) = (e s b X a:R)) ∧
    (∀ s b X a, |(e s b X a:ℝ)| ≤ (p:ℝ)) ∧
    ((α₀:ℕ):ℝ) ≤ 4*signal k ν e U ∧
    energy k ν e U ≤ 4*((α₀:ℕ):ℝ)^2

theorem sufficient (hr : 1 ≤ rounds k) (P : Polynomial ℕ) (h : Weak k z (P.eval k)) :
    LevelFresh.Weak k z ((work P).eval k) := by
  obtain ⟨U,Y,hY,ν,V,e,hv,he,hb,ht,hs⟩ := h
  let i : I := ⟨0,by have := BinaryGate.many k hr; omega⟩
  let j : I := ⟨1,BinaryGate.many k hr⟩
  have hl : signal k ν e U ≤ 2*((α₀:ℕ):ℝ) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    exact (signal_sq k ν e U).trans (hs.trans (by rw [mul_pow]; norm_num))
  refine ⟨i,j,show 0 < (1:ℕ) from Nat.zero_lt_one,Tape × Y,inferInstance,coins k ν,
    fun a ↦ compile k i j U a.1 (V a.2),lift k e i j U,signal k ν e U,
    fun a ↦ gates k i j U a.1 P (hv a.2),lifted k e i j U V he,bounded k e i j U hb,ht,
    hl,mean k ν e i j U,fun s ↦ ?_⟩
  exact (second k ν e i j U s).le.trans hs

end

def Programs : Prop :=
  ∀ c : ℕ, ∃ P : Polynomial ℕ, ∀ᶠ i in atTop, Weak i (Query.depth c i) (P.eval i)

theorem programs (h : Programs) : LevelFresh.Programs := by
  intro c
  obtain ⟨P,hp⟩ := h c
  refine ⟨work P,?_⟩
  filter_upwards [hp,FreeSet.growing.eventually (eventually_ge_atTop 1)] with k hk hr
  exact sufficient k _ hr P hk

theorem family (hl : OuterLWE.Secure FreeSet.index aux) (h : Programs) :
    Operational.Reusable noise ∧ Full :=
  LevelFresh.family hl (programs h)

end FormalProof4FHE.LWE.GSWOneCircular.LevelBit
