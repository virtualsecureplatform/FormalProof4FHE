import FormalProof4FHE.LWE.GSWOneCircularNativeColumnFresh

/-! # A public challenge position in a linear dimension -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeColumn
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
open Recycle (rows encode mix recycle pack)

/-! ## The circuit cost of preparing the challenge -/

section

variable {n q : ℕ} [NeZero q]
local notation "N" => n.choose 2
local notation "Pos" => Triangle.Index n
local notation "Q" => ZMod q
local notation "Body" => Fin (n.choose 2) → ZMod q
local notation "Tri" => BatchTranscript (ZMod q) n (n.choose 2)
local notation "Test" => BatchTranscript (ZMod q) n (n.choose 2) → ProbComp Bool
local notation "coin" => ($ᵗ Bool)
local notation "One" => ($ᵗ ZMod q)

local notation "S" => batch q n (n.choose 2)

omit [NeZero q] in
theorem addition {w : ℕ} (hq : q = 2^w) (Y : Tri) :
    BatchSize (S w) w (fun X ↦ X + Y) (adder w) := by
  constructor
  · intro i j
    exact (plus hq (input.mask i j) (constant (Y.1 i j))).budget (by omega)
  intro j
  exact (plus hq (input.body j) (constant (Y.2 j))).budget (by omega)

theorem inspect_size {w m : ℕ} (hq : q = 2^w) (a : ℕ) (F : Test) (c : Pos)
    (hf : Mixture (S w) F m) :
    Mixture (S w) (inspect a F c) ((n+1)*N*w*adder w + m) := by
  let tape : ProbComp (Bool × Q × Body) := do
    let b ← coin
    let x ← One
    let f ← $ᵗ Body
    return (b,x,f)
  let Z := fun t : Bool × Q × Body ↦
    change c (move (pair c).1 (pair c).2 a t.1 t.2.1) (amount t.1 t.2.1) + front c.val t.2.2
  have he : inspect a F c = fun X ↦ tape >>= fun t ↦ F (X + Z t) := by
    funext X
    simp only [inspect,probe,guess,prefixTest,tape,Z,bind_assoc,LawfulMonad.pure_bind,add_assoc]
  rw [he]
  exact IntervalCover.Circuit.randomized tape (fun t X ↦ X + Z t) F
    (fun t ↦ bundle (addition hq _)) hf

end

/-! ## Polynomially many pair positions -/

section

open Tangent.Clique.Direct.Flip.Original (size size_eq)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
variable (k : ℕ)
local notation "idx" => atRoot k
local notation "N" => dimension k
local notation "W" => width k
local notation "w" => width (atRoot k)
local notation "p" => modulus (atRoot k)
local notation "b" => width (atRoot k) - 2*scale k
local notation "ok" => atRoot k ≤ k

abbrev Tests (i n : ℕ) :=
  Triangle.Index n → BatchTranscript (ZMod (modulus (atRoot i))) n (n.choose 2) → ProbComp Bool

abbrev Inputs (i n : ℕ) :=
  batch (modulus (atRoot i)) n (n.choose 2) (width (atRoot i))

noncomputable def gap {n : ℕ} (F : Tests k n) :=
  advantage b (narrow idx) F

noncomputable def budget (P : Polynomial ℕ) :=
  let W₀ := (Polynomial.X+1)^2
  (size+1)*size^2*W₀*(W₀*(4*W₀+2))+P

theorem efficient {n : ℕ} (hk : ok) (hn : n ≤ N) (P : Polynomial ℕ)
    (F : BatchTranscript (ZMod p) n (n.choose 2) → ProbComp Bool)
    (hf : Mixture (Inputs k n) F (P.eval k)) (c : Triangle.Index n) :
    Mixture (Inputs k n) (inspect b F c) ((budget P).eval k) := by
  obtain ⟨I,hI,z,f,hz,ht,hf',he⟩ :=
    inspect_size (show p = 2^w by unfold modulus; rfl) b F c hf
  refine ⟨I,hI,z,f,hz,ht,fun i ↦ (hf' i).budget ?_,he⟩
  have h₁ : n.choose 2 ≤ N^2 := (Nat.choose_le_pow n 2).trans (Nat.pow_le_pow_left hn _)
  have h₂ : w ≤ W := (NativeTriangle.bits_fit k hk).2.2
  have h₃ : (budget P).eval k = (N+1)*N^2*W*adder W + P.eval k := by
    simp only [budget,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
      Polynomial.eval_X,Polynomial.eval_one,Polynomial.eval_ofNat,size_eq]
    rfl
  rw [h₃]
  unfold adder
  gcongr

theorem factor_iff {m : ℕ → ℕ} (hm : ∀ᶠ i in atTop, 2 ≤ m i ∧ m i ≤ dimension i)
    {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i) :
    negligible (fun i ↦ ENNReal.ofReal ((2 * ((m i).choose 2 : ℝ)) * f i)) ↔
    negligible (fun i ↦ ENNReal.ofReal (f i)) := by
  constructor
  · intro h
    refine negligible_of_eventuallyLE ?_ h
    filter_upwards [hm] with i hi
    apply ENNReal.ofReal_le_ofReal
    apply le_mul_of_one_le_left (hf i)
    have hc : (1 : ℝ) ≤ ((m i).choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos hi.1
    linarith
  intro h
  refine negligible_of_eventuallyLE ?_ (scaled (2*size^2) h)
  filter_upwards [hm] with i hi
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_right _ (hf i)
  simp only [Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_ofNat,size_eq]
  have ht := (Nat.choose_le_pow (m i) 2).trans (Nat.pow_le_pow_left hi.2 _)
  exact_mod_cast Nat.mul_le_mul_left 2 ht

noncomputable def chosen {n : ℕ}
    (F : BatchTranscript (ZMod p) n (n.choose 2) → ProbComp Bool) : Tests k n :=
  inspect b F

theorem table_iff {m : ℕ → ℕ} (hm : ∀ᶠ i in atTop, 2 ≤ m i ∧ m i ≤ dimension i)
    (F : ∀ i, BatchTranscript (ZMod (modulus (atRoot i))) (m i) ((m i).choose 2) →
      ProbComp Bool) :
    negligible (fun i ↦ ENNReal.ofReal
      |score (Triangle.source (width (atRoot i) - 2*scale i) (narrow (atRoot i)) (m i)) (F i) -
        score ($ᵗ BatchTranscript (ZMod (modulus (atRoot i))) (m i) ((m i).choose 2)) (F i)|) ↔
    negligible (fun i ↦ ENNReal.ofReal (gap i (chosen i (F i)))) := by
  simp only [gap,chosen,advantage_eq,identity_abs]
  exact factor_iff hm (fun i ↦ abs_nonneg _)

variable (m : NativeTriangle.DimFamily)

theorem dim_bound : ∀ᶠ i in atTop, 2 ≤ m.len i ∧
    m.len i ≤ dimension i := by
  filter_upwards [smaller] with i hi
  refine ⟨?_,m.upper i⟩
  apply le_trans _ (m.lower i hi)
  rw [NativeTriangle.dim_eq i hi]
  omega

/-- The challenge index is public. Its mask and response are drawn after
the other columns have been sampled. Only the completed table reaches the test. -/
theorem circular_iff (hl : Hard dimension) : Circular ↔
    ∀ (P : Polynomial ℕ) (D : ∀ i, ViewObserver i), Small D P →
      negligible (fun i ↦ ENNReal.ofReal
        (gap i (chosen i (NativeTriangle.observer m i (D i))))) := by
  rw [NativeTriangle.circular_iff m hl]
  exact forall_congr' fun _ ↦ forall_congr' fun D ↦ forall_congr' fun _ ↦
    table_iff (dim_bound m) (fun i ↦ NativeTriangle.observer m i (D i))

/-- A sufficient generalization to arbitrary polynomial-size tests of
the public index and the table of hints with one fresh challenge. -/
theorem circular_of_all (hl : Hard dimension)
    (hs : ∀ (P : Polynomial ℕ) (F : ∀ i, Tests i (m.len i)),
      (∀ᶠ i in atTop, ∀ c, Mixture (NativeTriangle.signals m i) (F i c) (P.eval i)) →
      negligible (fun i ↦ ENNReal.ofReal (gap i (F i)))) : Circular := by
  apply (circular_iff m hl).mpr
  intro P D hd
  apply hs (budget (NativeTriangle.budget P))
  filter_upwards [smaller] with i hi c
  exact efficient i hi (m.upper i) _ _ (NativeTriangle.efficient m i hi P _ (hd i)) c

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeColumn
