import FormalProof4FHE.LWE.GSWOneCircularPublicChallengeSecurity

/-! # Single-ciphertext two-stage adversaries in the operational IND-CPA bound -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.TwoStage
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWAccumulator GSWMasking GSWPublicKey
open GSWQuadraticPreimageGSW (StoredAdversary)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open Switch.Slice.Partial.Graph.Gates.Unread (loss)
open FiniteBlock (Ordinary work masking bias)
open Finset
open PublicChallenge (levels inputs post Fits extra)

/-! ## Two adversary stages with a single supplied ciphertext -/

section

variable (k : ℕ)
local notation "W" => width k
local notation "g" => native k
local notation "S" => StoredParity.Circuit.wires k
local notation "Row" => Fin (dimension k+1)
local notation "Col" => Fin ((dimension k+1) * (levels k))
local notation "Input" => StoredParity.Circuit.View k × (Bool → StoredCiphertext (native k) (dimension k+1))
local notation "Single" => StoredParity.Circuit.View k × StoredCiphertext (native k) (dimension k+1)
local notation "Arith" => Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.wires
variable (χ : ProbComp (ZMod (modulus k)))

def delivered (m : Bool) (X : Input) : Single := (X.1,X.2 m)

def source : Signals (Single) :=
  pull Prod.fst S ∪ {f | ∃ i : Row, ∃ j : Col, f ∈ Arith W
    (fun Y ↦ ciphertextView g Y.2 i j)}

theorem route (m : Bool) :
    Builds (inputs k) (pull (delivered k m) (source k)) 0 := by
  apply Builds.wires
  rintro _ ⟨_,(⟨v,hv,rfl⟩|⟨i,j,l,rfl⟩),rfl⟩
  · exact Or.inl ⟨v,hv,rfl⟩
  exact Or.inr ⟨(m,i,j),l,rfl⟩

variable {σ : Type} (first : StoredParity.Circuit.View k → Bool × Bool × σ)
  (last : σ → StoredCiphertext (native k) (dimension k+1) → Bool)

def outputs : Signals (Single) :=
  {fun Y ↦ (first Y.1).1, fun Y ↦ (first Y.1).2.1,
    fun Y ↦ last (first Y.1).2.2 Y.2}

def success (bit : Bool) (X : Input) : Bool :=
  let y := first X.1
  bit == last y.2.2 (X.2 (if bit then y.1 else y.2.1))

theorem gate {b : ℕ} (hb : Builds (source k) (outputs k first last) b) (bit : Bool) :
    Builds (inputs k) {success k first last bit} (2*b+3) := by
  let bank (m : Bool) := pull (delivered k m) (outputs k first last)
  have hx (m : Bool) : Builds (inputs k) (bank m) b := by
    simpa only [zero_add] using (route k m).series (hb.subst (delivered k m))
  let U := bank false ∪ bank true
  let msg (X : Input) : Bool := if bit then (first X.1).1 else (first X.1).2.1
  let guess (m : Bool) (X : Input) := last (first X.1).2.2 (X.2 m)
  have hm : msg ∈ U := by
    left
    cases bit
    · exact ⟨_,Or.inr (Or.inl rfl),rfl⟩
    exact ⟨_,Or.inl rfl,rfl⟩
  have h0 : guess false ∈ U := Or.inl ⟨_,Or.inr (Or.inr rfl),rfl⟩
  have h1 : guess true ∈ U := Or.inr ⟨_,Or.inr (Or.inr rfl),rfl⟩
  have he : success k first last bit = fun X ↦
      bit == ((!msg X && guess false X) || (msg X && guess true X)) := by
    funext X
    change (bit == last (first X.1).2.2 (X.2 (msg X))) = _
    cases h : msg X <;> simp [guess]
  rw [he,two_mul]
  exact ((hx false).parallel (hx true)).series
    (combine (.gate hm h0 (fun x y ↦ !x && y)) (.gate hm h1 (· && ·))
      (fun x y ↦ bit == (x || y)))

end

/-! ## Independent random tapes for message choice and guessing -/

section

variable (k : ℕ)
local notation "view" => StoredParity.Circuit.View k
local notation "CT" => StoredCiphertext (native k) (dimension k+1)
local notation "Attack" => StoredAdversary (native k) (dimension k) (publicSamples k)
local notation "Input" => StoredParity.Circuit.View k × (Bool → StoredCiphertext (native k) (dimension k+1))
local notation "Triple" A:arg => Bool × Bool × GSWMasking.Adversary.State A
variable (χ : ProbComp (ZMod (modulus k)))

/-- A fixed choice of both tapes yields a circuit on the stored key and
one ciphertext. The two chosen messages depend on the key and first
tape only. The second stage may use the entire saved state. -/
def Bounded (A : Attack) (b : ℕ) : Prop :=
  ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J)
    (p : ProbComp I) (r : ProbComp J) (first : I → view → Triple A)
    (last : J → A.State → CT → Bool),
    (∀ X, evalDist (A.chooseMessages X) = evalDist ((fun i ↦ first i X) <$> p)) ∧
    (∀ s C, evalDist (A.distinguish s C) = evalDist ((fun j ↦ last j s C) <$> r)) ∧
    ∀ i j, Builds (source k) (outputs k (first i) (last j)) b

theorem fits {A : Attack} {b : ℕ} (h : Bounded k A b) : Fits k A (2*b+3) := by
  obtain ⟨I,J,hI,hJ,p,r,first,last,hp,hr,hb⟩ := h
  let coins : ProbComp (Bool × I × J) := do
    let bit ← $ᵗ Bool
    let i ← p
    let j ← r
    return (bit,i,j)
  let result (z : Bool × I × J) := success k (first z.2.1) (last z.2.2) z.1
  have he (Y : Input) : evalDist (post k A Y) =
      evalDist (coins >>= fun z ↦ pure (result z Y)) := by
    simp only [post,coins,bind_assoc,LawfulMonad.pure_bind]
    refine evalDist_bind_congr' _ fun bit ↦ ?_
    refine (SharedRandomness.evalDist_bind_eq_of_evalDist_eq (hp Y.1) _).trans ?_
    simp only [map_eq_bind_pure_comp,Function.comp_def,bind_assoc,LawfulMonad.pure_bind]
    refine evalDist_bind_congr' _ fun i ↦ ?_
    refine (SharedRandomness.evalDist_bind_eq_of_evalDist_eq (hr _ _) _).trans ?_
    simp only [map_eq_bind_pure_comp,Function.comp_def,bind_assoc,LawfulMonad.pure_bind,
      result,success]
  obtain ⟨Z,hZ,w,f,hw,hs,hf,ha⟩ := of_coins coins result
    (fun z ↦ gate k _ _ (hb z.2.1 z.2.2) z.1)
  refine ⟨Z,hZ,w,f,hw,hs,hf,fun Y ↦ ?_⟩
  exact (congrArg ENNReal.toReal (probOutput_congr (rfl : true = true) (he Y))).trans (ha Y)

theorem indCPA {d b : ℕ} {ε : ℝ} (hl : Ordinary k χ d (work k (extra k+(2*b+3))) ε)
    (hd : 0 < d) (hu : d ≤ (k+1)^5) (hb : (2*b+3) * (2*d) < (k+1)^15)
    (A : Attack) (hf : Bounded k A b) :
    bias k χ A ≤ loss k + ε + masking k :=
  PublicChallenge.indCPA k χ hl hd hu hb A (fits k hf)

end

end FormalProof4FHE.LWE.GSWOneCircular.TwoStage
