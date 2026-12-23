import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedMatrix

/-! # Matrix-only Boolean circuits for the lifted short relation -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine.Rigidity.Public.Rows.Projection
open LeftoverHash LatticeCrypto
open Correction.Affine (Secret Body)
open Correction.Affine.Rigidity.Public.Rows (Mask narrowBox)
open TFHE.NoiseBounds
open scoped Classical
variable (k : ℕ)

local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "pub" => publicSamples k
local notation "E" => wideRadius k
local notation "row" => publicColumn (native k) (n := N) (p := pub)
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "V" => Fin N → R

open Sum (inl inr)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic (Has BatchSize)
open IntervalCover.Circuit.Gates.Validation (residue residueCost)
open GSWQuadraticPreimageGSW
local notation "W" => width k
local notation "Q" => StoredParity.signal (native k) pub
local notation "col" => Fin.natAdd (publicSamples k)

open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic (constant)
open IntervalCover.Circuit.Gates.Validation (select)
open IntervalCover.Circuit.Gates.Plan (rewire)

def input : Signals (Instance k) :=
  Set.range fun t : Fin M × Coord k × Fin W ↦ fun T : Instance k ↦
    (word W (T t.1 t.2.1)).getLsbD t.2.2.val

abbrev Algorithm := Instance k → Vec k

def FitsAll (G : Algorithm k) (a : ℕ) :=
  ∀ i, Has (input k) W (fun T ↦ G T i) a

def encode (v : View k) := table k (raw k v)
def read (T : Instance k) := save (extract k T)

theorem encode_wires : Builds (Circuit.wires k) (pull (encode k) (input k)) 0 := by
  let S := Circuit.wires k
  have ha := Builds.parallel (Builds.parallel (Builds.wires (Set.Subset.refl S))
    (Builds.constant S false)) (Builds.constant S true)
  refine Builds.series ha (.wires ?_)
  rintro _ ⟨_,⟨⟨j,i,d⟩,rfl⟩,rfl⟩
  rcases i with _|i|i
  · exact Or.inl (Or.inl ⟨_,⟨(none,j,d),rfl⟩,rfl⟩)
  · exact Or.inl (Or.inl ⟨_,⟨(some i,j,d),rfl⟩,rfl⟩)
  let b := (word W ((-Matrix.fromCols (gadgetBlock k) 1) j i)).getLsbD d.val
  change (fun _ : View k ↦ b) ∈ _
  cases b
  · exact Or.inl (Or.inr rfl)
  exact Or.inr rfl

theorem read_wires : pull (read k) (Circuit.wires k) ⊆ input k := by
  rintro _ ⟨_,⟨_,⟨⟨i,j,d⟩,rfl⟩,rfl⟩,rfl⟩
  simp only [Function.comp_def,read,readView_storeTranscript]
  cases i with
  | none => exact ⟨(j,inl (),d),rfl⟩
  | some i => exact ⟨(j,inr (inl i),d),rfl⟩

def unsigned (G : Algorithm k) : Solver k := fun v ↦
  (G (encode k v) (inl ()),fun i ↦ G (encode k v) (inr (inl i)))

theorem small_unsigned (G : Algorithm k) {a : ℕ} (hg : FitsAll k G a) :
    Small k (unsigned k G) a := by
  have h (i) : Has (Circuit.wires k) W (fun v ↦ G (encode k v) i) a := by
    simpa only [zero_add] using Builds.series (encode_wires k)
      (rewire (hg i) (u := encode k) (Set.Subset.refl _))
  exact ⟨h _,fun i ↦ h _⟩

def complete (f : Guess k) : Algorithm k := fun T ↦ solution k (extract k T) (f (read k T))

noncomputable def cost (B : Polynomial ℕ) :=
  let w := (Polynomial.X + 1)^2
  System.cost B + w*(B+B+1+0+1)

theorem complete_gates (f : Guess k) (B : Polynomial ℕ) (hf : Fits k f (B.eval k)) :
    FitsAll k (complete k f) ((cost B).eval k) := by
  have he : (cost B).eval k = W * (B.eval k+0+1) + residueCost N W (B.eval k) +
      W * (B.eval k+B.eval k+1+0+1) := by
    simp only [cost,System.cost,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_one,
      Polynomial.eval_ofNat,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_zero,
      Tangent.Clique.Direct.Flip.Original.size_eq]
    rfl
  have hs (i : Fin N) : Builds (input k) {fun T ↦ f (read k T) i} (B.eval k) := by
    have h := Builds.series (.wires (read_wires k)) ((hf i).subst (read k))
    simpa only [pull,Set.image_singleton,zero_add,Function.comp_def] using h
  unfold FitsAll
  rw [he]
  rintro (_|i|i|j)
  · exact (constant 1).budget (Nat.zero_le _)
  · have h := select (w := W) (hs i) (constant (-1:R))
    simp only [complete,solution,Sum.elim_inr,Sum.elim_inl,Pi.neg_apply,binaryEmbed]
    have hn (b : Bool) : -(if b then (1:R) else 0) = if b then -1 else 0 := by
      cases b <;> simp
    simpa only [hn] using h.budget
      ((Nat.le_add_right _ (residueCost N W (B.eval k))).trans
        (Nat.le_add_right _ (W*(B.eval k+B.eval k+1+0+1))))
  · have h : Builds (input k) {fun T ↦ factor k i (f (read k T))} (B.eval k+B.eval k+1) := by
      rcases i with ⟨u,v⟩
      cases v using Fin.cases with
      | zero =>
        simpa [factor] using (hs u).budget (Nat.le_add_right (B.eval k) (B.eval k) |>.trans
          (Nat.le_add_right _ 1))
      | succ v => simpa [factor] using combine (hs u) (hs v) (· && ·)
    exact (select h (constant 1)).budget (Nat.le_add_left _ _)
  have hx : BatchSize (input k) W (extract k) 0 := by
    constructor
    · intro i l
      apply Builds.wires
      rintro _ ⟨u,rfl⟩
      exact ⟨(l,inr (inl i),u),rfl⟩
    intro l
    apply Builds.wires
    rintro _ ⟨u,rfl⟩
    exact ⟨(l,inl (),u),rfl⟩
  exact (residue (native k) pub (show modulus k = 2^W by unfold modulus; rfl)
    hx hs j).budget ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
