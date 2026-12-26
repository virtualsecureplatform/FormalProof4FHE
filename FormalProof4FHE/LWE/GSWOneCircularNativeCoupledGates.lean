import FormalProof4FHE.LWE.GSWOneCircularNativeCoupledIndependent

/-! # Polynomial-size observers of both masks and both responses -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeCoupled
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow observe blank)
open Extrapolate (score)

open NativeBias (uniform_average iid_average)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open TFHE.NoiseBounds
open Mini.Remix (atRoot smaller square_bound poly_mono index_negligible)
open HelperEntropy (padding modulus_split high)
open LeftoverHash (binarySubsetSum)
open NativeExtend (medium)
open NativeTranspose (times transposed exchange)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

section

variable {n m q : ℕ}
local notation "K" => Bits n
local notation "Mask" => Matrix (Fin n) (Fin m) (ZMod q)
local notation "Box" => Fin n → Matrix (Fin n) (Fin m) (ZMod q)
local notation "L" => (n+1)*m
local notation "Long" => Fin ((n+1)*m) → ZMod q
local notation "Batch" => BatchTranscript (ZMod q) n ((n+1)*m)
variable {w a b : ℕ}
local notation "Test" =>
  BatchTranscript (ZMod q) n ((n+1)*m) × BatchTranscript (ZMod q) n ((n+1)*m) → ProbComp Bool
local notation "Wire" => batch q n ((n+1)*m) w

def joint {X : Type} (S : Signals X) : Signals (X × X) :=
  pull Prod.fst S ∪ pull Prod.snd S

theorem pair {X Y : Type} {S : Signals X} {U : Signals Y} (F G : X → Y)
    (f : Builds S (pull F U) a) (g : Builds S (pull G U) b) :
    Builds S (pull (fun x ↦ (F x,G x)) (joint U)) (a+b) := by
  simpa only [joint,pull,Set.image_union,Set.image_image,Function.comp_def] using f.parallel g

theorem compose {X Y : Type} {S : Signals X} {U : Signals Y} (F : X → Y)
    (h : Builds S (pull F U) a) {D : Y → ProbComp Bool} (hd : Mixture U D b) :
    Mixture S (fun x ↦ D (F x)) (a+b) := by
  obtain ⟨I,hI,p,f,hp,hs,hg,he⟩ := hd
  refine ⟨I,hI,p,fun i x ↦ f i (F x),hp,hs,?_,fun x ↦ he (F x)⟩
  intro i
  have hb := (hg i).subst F
  rw [show pull F {f i} = {fun x ↦ f i (F x)} from Set.image_singleton] at hb
  exact h.series hb

theorem identity {X : Type} (S : Signals X) : Builds S (pull id S) 0 :=
  .wires (by rintro _ ⟨f,hf,rfl⟩; exact hf)

theorem right_word (hq : q = 2^w) (E : Box) (B : Mask) (t : K) (f : Long)
    (i : Fin n) (j : Fin L) :
    Has Wire w (fun X : Batch ↦ (simulated E B t f X).1 i j) (adder w) := by
  obtain ⟨⟨r,c⟩,rfl⟩ := (index n m).surjective j
  cases r with
  | none =>
    simp only [simulated,response,layout,entry,Equiv.coe_fn_mk,Matrix.of_apply,
      Equiv.symm_apply_apply,Option.elim_none]
    exact (constant _).budget (Nat.zero_le _)
  | some r =>
    simp only [simulated,response,layout,entry,Equiv.coe_fn_mk,Matrix.of_apply,
      Equiv.symm_apply_apply,Option.elim_some,mirror,unfoldMask]
    exact (plus hq (input.mask r (index n m (some i,c))) (constant (E r i c))).budget (by omega)

theorem left_word (hq : q = 2^w) (E : Box) (A : Mask) (v : Long)
    (i : Fin n) (j : Fin L) :
    Has Wire w (fun Y : Batch ↦ (recover E A v Y).1 i j) (adder w) := by
  obtain ⟨⟨r,c⟩,rfl⟩ := (index n m).surjective j
  cases r with
  | none =>
    simp only [recover,layout,entry,Equiv.coe_fn_mk,Matrix.of_apply,
      Equiv.symm_apply_apply,Option.elim_none]
    exact (constant _).budget (Nat.zero_le _)
  | some r =>
    simp only [recover,layout,entry,Equiv.coe_fn_mk,Matrix.of_apply,
      Equiv.symm_apply_apply,Option.elim_some,mirror,unfoldMask,Equiv.coe_fn_symm_mk,sub_eq_add_neg]
    exact (plus hq (input.mask r (index n m (some i,c))) (constant (-E i r c))).budget (by omega)

def price (n w : ℕ) := n * (adder w + adder w) + adder w

def cost (n m w : ℕ) := (n+1)*((n+1)*m)*w*price n w

theorem right (hq : q = 2^w) (E : Box) (B : Mask) (t : K) (f : Long) :
    BatchSize Wire w (simulated E B t f) (price n w) := by
  constructor
  · exact fun i j ↦ (right_word hq E B t f i j).budget (Nat.le_add_left _ _)
  intro j
  let F := fun (i : Fin n) (X : Batch) ↦
    binaryEmbed t i * (simulated E B t f X).1 i j
  have hf (i : Fin n) : Has Wire w (F i) (adder w) := by
    cases h : t i
    · simp only [F,binaryEmbed,h,Bool.false_eq_true,ite_false,zero_mul]
      exact (constant 0).budget (Nat.zero_le _)
    simpa only [F,binaryEmbed,h,ite_true,one_mul] using! right_word hq E B t f i j
  have hs := plus hq (Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.sum
    hq F hf Finset.univ) (constant (f j))
  rw [Finset.card_univ,Fintype.card_fin,add_zero] at hs
  exact hs

theorem left (hq : q = 2^w) (E : Box) (A : Mask) (v : Long) :
    BatchSize Wire w (recover E A v) (price n w) := by
  constructor
  · exact fun i j ↦ (left_word hq E A v i j).budget (Nat.le_add_left _ _)
  exact fun j ↦ (constant (v j)).budget (Nat.zero_le _)

theorem first_test (hq : q = 2^w) (E : Box) (D : Test)
    (hd : Mixture (joint Wire) D b) (B : Mask) (t : K) (f : Long) :
    Mixture Wire (first E D B t f) (cost n m w + b) := by
  have h := pair id _ (identity Wire) (bundle (right hq E B t f))
  rw [zero_add] at h
  exact compose _ h hd

theorem second_test (hq : q = 2^w) (E : Box) (D : Test)
    (hd : Mixture (joint Wire) D b) (A : Mask) (v : Long) :
    Mixture Wire (second E D A v) (cost n m w + b) := by
  have h := pair _ id (bundle (left hq E A v)) (identity Wire)
  rw [add_zero] at h
  exact compose _ h hd

end

/-! ## The polynomial gate bound -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "q" => modulus k
local notation "Box" => NativeTranspose.Interior k
local notation "W" => width k
local notation "signals" => batch (modulus k) (dimension k) ((dimension k+1)*count k) (width k)

noncomputable def polynomial (P : Polynomial ℕ) :=
  let w : Polynomial ℕ := (Polynomial.X+1)^2
  let A := w * (4*w + 2)
  (size+1)*samples*w*(size*(A+A)+A)+P

theorem polynomial_eval (P : Polynomial ℕ) :
    (polynomial P).eval k = cost N M W + P.eval k := by
  simp only [polynomial,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_X,Polynomial.eval_one,Polynomial.eval_ofNat,length_eq,size_eq]
  rfl

theorem two_sides (P : Polynomial ℕ) (E : Box) (D : Test k)
    (hd : Mixture (joint signals) D (P.eval k)) :
    TwoSides k E D ((polynomial P).eval k) := by
  have hq : q = 2^W := by unfold modulus; rfl
  rw [polynomial_eval]
  exact ⟨first_test hq E D hd,second_test hq E D hd⟩

theorem public_independent (hl : Hard dimension) (P : Polynomial ℕ)
    (E : ∀ i, NativeTranspose.Interior i) (D : ∀ i, Test i)
    (hd : ∀ i, Mixture (joint (batch (modulus i) (dimension i)
      ((dimension i+1)*count i) (width i))) (D i) (P.eval i)) :
    negligible (fun i ↦ ENNReal.ofReal |independent i (E i) (D i) - uniform (E i) (D i)|) :=
  independent_secure hl (polynomial P) E D (fun i ↦ two_sides i P (E i) (D i) (hd i))

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeCoupled
