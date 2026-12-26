import FormalProof4FHE.LWE.GSWOneCircularDigitScheduleGraph

/-! # Selecting a block from an observer's record of mask queries -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.DigitSchedule
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open NativeSparse (Tree Random)
open DigitSlice (Observers Noises Secure maskAt)
open IntervalBits (out)
open NativeFixedBody (patch)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow)
open GSWQuadraticPreimageGSW
open NativeHints (address address_pair address_public address_body)
open NativeBlock (Price)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)
open DigitSlice (Flat face Relevant Needed ActiveBudget coefficient residual)
open DigitOwner (AtRow table)
open DigitStream (Machine Run visit finish nextState simulate send sendRight leftState
  columns changeMask localColumn)
open NativeLibrary (Free Sparse first library first_free first_gate gateBound gate_bound)
open DigitProbe (Link Private PrivateCoins Interior)
open Extrapolate (score)
open Sketch (accept)
open Switch.Slice.Partial.Graph.Gates.Unread (Entries rows heavy)

/-! ## Circuit cost of selecting the first block without an expensive pair -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "S" => StoredParity.Circuit.wires k

local notation "view" => StoredParity.Circuit.View k
local notation "Graph" => Finset (Triangle.Index (dimension k))
local notation "Idx" => Fin (Nat.choose (dimension k) 2 + 1)
local notation "Book" => Fin (Nat.choose (dimension k) 2 + 1) → Finset (Fin (dimension k))
local notation "Fn" => StoredParity.Circuit.View k → Bool

local notation "Flags" => StoredParity.Circuit.View k → Finset (Triangle.Index (dimension k))
local notation "tap" F:arg => fun x ↦ (pure (F x) : ProbComp Bool)
open Tangent.Clique.Direct.Flip.Original (size size_eq)

def Cheap (H : Flags) (n : ℕ) :=
  ∀ u, Builds S {fun x ↦ decide (u ∈ H x)} n

def expand (G : Graph) : Entries N := G ×ˢ Finset.univ

theorem expanded (G : Graph) : heavy (expand k G) 1 = G := by
  have hn := dimension_ge k
  ext u
  by_cases h : u ∈ G
  · simp [heavy,rows,expand,h]
    exact ⟨⟨0,Nat.lt_of_succ_lt hn⟩,Finset.mem_univ _⟩
  · simp [heavy,rows,expand,h]

theorem first_size (B : Book) (H : Flags) (J : Polynomial ℕ)
    (h : Cheap k H (J.eval k)) (i : Idx) :
    Builds S {fun x ↦ decide (first B (H x) = i)} ((gateBound J).eval k) := by
  have he : ∀ u j, Builds S {fun x ↦ decide ((u,j) ∈ expand k (H x))} (J.eval k) := by
    intro u j
    simpa [expand] using h u
  have ht := first_gate B (fun x ↦ expand k (H x)) he 1 i
  simp only [expanded] at ht
  exact ht.budget ((Nat.le_add_right _ _).trans (gate_bound k J))

noncomputable def keep (B : Book) (H : Flags) (f : Fn) (i : Idx) (x : view) :=
  f x && decide (first B (H x) = i)

noncomputable def gates (P J : Polynomial ℕ) := P + gateBound J + 1

theorem keep_size (B : Book) (H : Flags) (P J : Polynomial ℕ)
    (h : Cheap k H (J.eval k)) (f : Fn) (hf : Builds S {f} (P.eval k)) (i : Idx) :
    Mixture S (tap (keep k B H f i)) ((gates P J).eval k) := by
  apply NativeAdaptive.deterministic
  rw [gates,Polynomial.eval_add,Polynomial.eval_add,Polynomial.eval_one]
  exact combine hf (first_size k B H J h i) (· && ·)

theorem partition (B : Book) (H : Flags) (f : Fn) (x : view) :
    (∑ i, accept (pure (keep k B H f i x))) = accept (pure (f x)) := by
  rw [Finset.sum_eq_single (first B (H x))]
  · simp [keep]
  · intro i _ hi
    simp [keep,Ne.symm hi,Sketch.accept]
  · simp

noncomputable def pieces : Polynomial ℕ := size^2 + 1

theorem pieces_bound : Fintype.card (Idx) ≤ pieces.eval k := by
  rw [pieces,Polynomial.eval_add,Polynomial.eval_pow,Polynomial.eval_one,size_eq,Fintype.card_fin]
  exact Nat.add_le_add_right (Nat.choose_le_pow _ _) _

end

/-! ## The adaptive observation model and charging of successful runs -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Pos" => Fin (dimension k)
local notation "Mask" => PlantedMasks.Mask k
local notation "Body" => Correction.Affine.Body k
local notation "Col" => Fin (count k)
local notation "Raw" => HelperEntropy.Observation k
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "Wg" => TFHE.Gadget.Base.Parameters.levels (native k)
local notation "Level" => Fin Wg

local notation "Observer" T:arg => Machine (Fin (count k))
  (Fin (dimension k) → ZMod (modulus k)) T

local notation "view" => StoredParity.Circuit.View k
local notation "CList" => List (Fin (count k))
local notation "Idx" => Fin (Nat.choose (dimension k) 2 + 1)
local notation "Book" => Fin (Nat.choose (dimension k) 2 + 1) → Finset (Fin (dimension k))
local notation "Fn" => StoredParity.Circuit.View k → Bool

local notation "Prices" => Fin (count k) → ℕ
local notation "Visits" => StoredParity.Circuit.View k → List (Fin (count k))
local notation "tap" F:arg => fun x ↦ (pure (F x) : ProbComp Bool)
open Tangent.Clique.Direct.Flip.Original (size size_eq)

theorem cap {X : Type} [Fintype X] (r m : ℕ) (F : X → ℕ) :
    ∃ v : ℕ, v*r ≤ m ∧ ∀ x, F x * r ≤ m → F x ≤ v := by
  by_cases hr : r = 0
  · exact ⟨∑ x, F x,by simp [hr],fun x _ ↦
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ x)⟩
  exact ⟨m/r,Nat.div_mul_le_self _ _,fun x hx ↦
    (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hr)).mpr hx⟩

/-- The program can keep the whole transcript. The interfaces need
bounds only at product columns indexed by two distinct bits. -/
structure Plan (f : Fn) where
  State : Type
  D : Observer State
  init : (Body) → State
  ask : Prices
  reply : Prices
  trace : Visits
  link : ∀ (i j : Pos), i ≠ j → ∀ (d : Level),
    let c := levelRow k (i,j.succ) d
    Link D c (ask c) (reply c)
  run : ∀ (A : Mask) (y : Body),
    Run D (columns k A) (init y) (trace (save (A,y))) (out k (tap f) (A,y))

variable {f : StoredParity.Circuit.View k → Bool} (p : Plan k f)

def price (c : Col) := p.reply c + p.ask c

def marks (m : ℕ) (x : view) := busy k (price k p) m (p.trace x)

def Total (d m : ℕ) :=
  ∀ x, f x = true → 2 * bill k (price k p) (p.trace x) * d.choose 2 ≤ Nat.choose N 2 * (m+1)

def Avoids (B : Book) (m : ℕ) :=
  ∀ x, f x = true → Free (B (first B (marks k p m x))) (marks k p m x)

theorem select {d m : ℕ} (hd : 2 ≤ d) (hn : d ≤ N) (h : Total k p d m) :
    ∃ B : Book, (∀ i, (B i).card = d) ∧ Avoids k p B m := by
  obtain ⟨B,hB,hg⟩ := library hd hn
  exact ⟨B,hB,fun x hx ↦ first_free B _ (hg _ (sparse k _ _ _ (h x hx)))⟩

noncomputable def choosePath (B : Book) (m : ℕ) (a : Idx) (L : CList) :=
  decide (first B (busy k (price k p) m L) = a)

noncomputable def piece (B : Book) (m : ℕ) (a : Idx) : ViewObserver k :=
  tap (keep k B (marks k p m) f a)

theorem value (B : Book) (m : ℕ) (a : Idx) (X : Raw) :
    out k (piece k p B m a) X =
      if choosePath k p B m a (p.trace (save X)) then out k (tap f) X else 0 := by
  unfold choosePath
  change _ = if decide (first B (marks k p m (save X)) = a) then _ else _
  by_cases h : first B (marks k p m (save X)) = a <;>
    simp [out,piece,keep,h]

theorem nonzero (B : Book) (m : ℕ) (a : Idx) (X : Raw)
    (h : out k (piece k p B m a) X ≠ 0) :
    f (save X) = true ∧ first B (marks k p m (save X)) = a := by
  by_contra! he
  apply h
  by_cases hf : f (save X) = true
  · simp [out,piece,keep,he hf]
  · simp [out,piece,keep,hf]

end

end FormalProof4FHE.LWE.GSWOneCircular.DigitSchedule
