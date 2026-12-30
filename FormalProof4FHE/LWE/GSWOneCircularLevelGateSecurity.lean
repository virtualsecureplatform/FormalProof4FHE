import FormalProof4FHE.LWE.GSWOneCircularLevelGateDistribution

/-! # Weak parity gain on two independent encrypted bits -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.LevelGate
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
open LevelMoment (moment)

open OnePairPhase (Cost)

open LevelAmplitude (parity)

open ShiftSecret (move)

open BinaryGate (shift)

section
variable (k z m : ℕ)
local notation "w" => width (FreeSet.index k)
local notation "p" => modulus (FreeSet.index k)
local notation "d" => aux k
local notation "n" => Nat.choose (aux k) 2
local notation "S" => IntervalTriangle.signals k
local notation "I" => Fin (aux k)
local notation "R" => ZMod (modulus (FreeSet.index k))
local notation "Map" => IntervalTriangle.Table k → (Fin (aux k) → ZMod (modulus (FreeSet.index k))) ×
  ZMod (modulus (FreeSet.index k))
local notation "φ" => BinaryGate.phase k
local notation "h₀" => ((2^(width (FreeSet.index k)-6*z):ℕ):ℝ)
local notation "P₀" => ((modulus (FreeSet.index k)):ℝ)
local notation "Pad" => Bits (aux k) × Bool × Bool
local notation "Inputs" => (Bool × Bool) →
  Fin (Nat.choose (aux k) 2) → ZMod (modulus (FreeSet.index k))
local notation "Fn" => Bits (aux k) → (Bool × Bool) → IntervalTriangle.Table k → ℤ

open LevelBit (before work undo)

theorem start (i j : I) (U : Inputs) (u : Pad) {V : Map} (P : Polynomial ℕ)
    (hv : Cost k V (P.eval k)) :
    Cost k (fun X ↦ V (prepare k i j U u X)) ((before P).eval k) := by
  have hp : p = 2^w := by unfold modulus; rfl
  have h : Builds S (pull (move u.1) S) (ShiftSecret.gates d n w) :=
    bundle (ShiftSecret.cost u.1)
  have hv' := LevelResample.compose k h hv
  have hh := LevelResample.compose k (BinaryGate.into hp (shift k i j U u.2)) hv'
  have he : (d+1)*n*w*adder w + (ShiftSecret.gates d n w + P.eval k) ≤ (before P).eval k := by
    refine (Nat.add_le_add_left (ShiftSecret.price k P) _).trans ?_
    exact (le_trans (Nat.le_add_right _ (adder w + scaleCost w))
      (by rw [← add_assoc]; exact BinaryGate.budget k _))
  exact ⟨fun a ↦ (hh.1 a).budget he,hh.2.budget he⟩

theorem gates (i j : I) (U : Inputs) (u : Pad) {V : Map} (P : Polynomial ℕ)
    (hv : Cost k V (P.eval k)) :
    Cost k (compile k i j U u V) ((work P).eval k) := by
  have hp : p = 2^w := by unfold modulus; rfl
  have he := undo k u.1 (start k i j U u P hv)
  unfold compile LevelBit.signed
  by_cases hu : odd u.2 = true
  · simp only [hu,↓reduceIte]
    exact ⟨fun a ↦ (negate hp (he.1 a)).budget (LevelBit.budget k P),
      (negate hp he.2).budget (LevelBit.budget k P)⟩
  simp only [hu]
  have hb := (Nat.le_add_right _ _).trans (LevelBit.budget k P)
  exact ⟨fun a ↦ (he.1 a).budget hb,he.2.budget hb⟩

end

section
variable (k z m : ℕ)
local notation "I" => Fin (aux k)
local notation "R" => ZMod (modulus (FreeSet.index k))
local notation "Map" => IntervalTriangle.Table k → (Fin (aux k) → ZMod (modulus (FreeSet.index k))) ×
  ZMod (modulus (FreeSet.index k))
local notation "φ" => BinaryGate.phase k
local notation "h₀" => ((2^(width (FreeSet.index k)-6*z):ℕ):ℝ)
local notation "P₀" => ((modulus (FreeSet.index k)):ℝ)
local notation "Pad" => Bits (aux k) × Bool × Bool
local notation "Inputs" => (Bool × Bool) →
  Fin (Nat.choose (aux k) 2) → ZMod (modulus (FreeSet.index k))
local notation "Fn" => Bits (aux k) → (Bool × Bool) → IntervalTriangle.Table k → ℤ

/-- Pairwise messages are affine at every position. Only the output parity
coefficient and the second moment enter the gain. -/
def Weak (r l : ℕ) :=
  ∃ (L : Inputs) (V : Map) (e : Fn),
    BinaryGate.Linear k L ∧ Cost k V r ∧
    (∀ s b X, φ s (V X) = (e s b X:R)) ∧ (∀ s b X, |(e s b X:ℝ)| ≤ P₀) ∧
    P₀^2 ≤ l * (2*h₀*signal k L e - energy k L e)

theorem enough (hr : 3 ≤ rounds k) (hz : LevelAmplitude.Ready k z)
    (P Q : Polynomial ℕ) (ha : LevelGain.Fits k z (Q.eval k))
    (h : Weak k z (P.eval k) (Q.eval k)) :
    LevelPair.Enough k z ((LevelGain.size P Q).eval k) := by
  obtain ⟨L,V,e,hl,hv,he,hb,ht⟩ := h
  have hd := BinaryGate.many k (by omega)
  let i : I := ⟨0,by omega⟩
  let j : I := ⟨1,hd⟩
  exact LevelGain.row k z ($ᵗ Pad) (lift k i j L e) i j (show 0 < (1:ℕ) by decide)
    hr hz (LevelBit.work P) Q ha (fun u ↦ compile k i j L u V)
    (fun u ↦ gates k i j L u P hv) (lifted k i j L e V he)
    (bounded k i j L e hb) (mean k i j hl e)
    (fun s ↦ (second k i j hl e s).le) (signal_sq k L e) ht

end

def Programs : Prop :=
  ∀ c : ℕ, ∃ P Q : Polynomial ℕ, ∀ᶠ i in atTop, Weak i (Query.depth c i) (P.eval i) (Q.eval i)

theorem programs (h : Programs) : LevelPair.Programs := by
  intro c
  obtain ⟨P,Q,hp⟩ := h c
  refine ⟨LevelGain.size P Q,?_⟩
  filter_upwards [hp,LevelGain.fits c Q,LevelAmplitude.ready c,
    FreeSet.growing.eventually (eventually_ge_atTop 3)] with k hk ha hz hr
  exact enough k _ hr hz P Q ha hk

theorem family (hl : OuterLWE.Secure FreeSet.index aux) (h : Programs) :
    Operational.Reusable noise ∧ Full :=
  LevelPair.family hl (programs h)

end FormalProof4FHE.LWE.GSWOneCircular.LevelGate
