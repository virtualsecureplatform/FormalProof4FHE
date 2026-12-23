import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingSingle

/-! # Subset sums from a single public batch in Boolean circuits -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate
open Tangent.Clique.Direct.Flip.Original (size size_eq)

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "W" => width k
local notation "S" => StoredParity.Circuit.wires k
local notation "V" => View k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "raw" => batch (modulus k) N M W

open Filter
variable (f : Guess k)

local notation "Y" => Body k
local notation "signal" => StoredParity.signal (native k) (publicSamples k)

local notation "r₀" => publicSamples k
local notation "vec" => Recycle.Vec (modulus k) N
local notation "src" => Recycle.Table vec r₀
variable {m : ℕ}

open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

abbrev PairInput := Public k × Batch k
def publicWires : Signals (PairInput k) :=
  pull Prod.fst (batch (modulus k) N r₀ W) ∪ pull Prod.snd raw

def expand (c : Taps k m) (x : PairInput k) : Input k m :=
  ((fun i ↦ Recycle.recycle x.1 (poolTap k c i)), Recycle.recycle x.1 (checkTap k c), x.2)

theorem public_input : BatchSize (publicWires k) W (fun x : PairInput k ↦ x.1) 0 := by
  constructor
  · intro i j
    apply Builds.wires
    rintro _ ⟨a,rfl⟩
    exact Or.inl ⟨_,⟨(some i,j,a),rfl⟩,rfl⟩
  intro j
  apply Builds.wires
  rintro _ ⟨a,rfl⟩
  exact Or.inl ⟨_,⟨(none,j,a),rfl⟩,rfl⟩

theorem gather {X : Type} {Z : Signals X} {b : ℕ} (U : Fin m → Signals X)
    (h : ∀ i, Builds Z (U i) b) : Builds Z (⋃ i, U i) (m*b) := by
  have aux (T : Finset (Fin m)) : Builds Z (⋃ i ∈ T, U i) (T.card*b) := by
    induction T using Finset.induction_on with
    | empty => simp only [Finset.card_empty,zero_mul,Finset.notMem_empty,Set.iUnion_of_empty,
        Set.iUnion_empty]; exact .wires (Set.empty_subset _)
    | @insert i T hi ih =>
      rw [Finset.card_insert_of_notMem hi,Nat.succ_mul,add_comm,Finset.set_biUnion_insert]
      exact .parallel (h i) ih
  simpa using aux Finset.univ

noncomputable def remixCost (P : Polynomial ℕ) :=
  let w : Polynomial ℕ := (Polynomial.X+1)^2
  let cost := (size+1)*rowPolynomial*w*(samplesPoly*(0+w*(4*w+2)))
  poolSize P*cost + cost + 0

theorem expand_size (P : Polynomial ℕ) (c : Taps k ((poolSize P).eval k)) :
    Builds (publicWires k) (pull (expand k c) (wires k)) ((remixCost P).eval k) := by
  have h (t : Recycle.Coins r₀ M) := bundle (recycled
    (show modulus k = 2^W by unfold modulus; rfl) (public_input k) t)
  have u := gather (fun i ↦ pull (fun x : PairInput k ↦ Recycle.recycle x.1 (poolTap k c i)) raw)
    (fun i ↦ h (poolTap k c i))
  have z : Builds (publicWires k) (pull Prod.snd raw) 0 := .wires (fun _ hz ↦ Or.inr hz)
  simp only [remixCost,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_zero,
    Polynomial.eval_one,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_ofNat,
    size_eq,rowPolynomial_eval,samples_eval]
  simpa only [wires,pull,Set.image_union,Set.image_iUnion,Set.image_image,Function.comp_def,
    expand] using! (u.parallel (h (checkTap k c))).parallel z

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
