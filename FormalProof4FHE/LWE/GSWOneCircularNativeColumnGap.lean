import FormalProof4FHE.LWE.GSWOneCircularNativeTriangleCircuit

/-! # Trading one quadratic term for an ordinary equation -/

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

/-! ## Testing one ordinary column under a fixed binary secret -/

section

variable {n q : ℕ} [NeZero q]
local notation "Pos" => Triangle.Index n
local notation "Keys" => Bits n
local notation "Q" => ZMod q
local notation "Mask" => Recycle.Table (Recycle.Vec q n) (n.choose 2)
local notation "Vector" => Recycle.Vec q n
local notation "Body" => Fin (n.choose 2) → ZMod q
local notation "Tri" => BatchTranscript (ZMod q) n (n.choose 2)
local notation "Test" => BatchTranscript (ZMod q) n (n.choose 2) → ProbComp Bool
local notation "coin" => ($ᵗ Bool)
local notation "One" => ($ᵗ ZMod q)

def change (c : Pos) (v : Vector) (z : Q) : Tri :=
  (rows (Pi.single c v),Pi.single c z)

def shifted (F : Test) (Y : Tri) : Test := fun X ↦ F (X + Y)

noncomputable def mean (s : Keys) (f : Body) (F : Test) :=
  𝔼 A : Mask, Pr[= true | F (encode (binaryEmbed s) A f)].toReal

omit [NeZero q] in
theorem change_eq (s : Keys) (f : Body) (A : Mask) (c : Pos) (v : Vector) (z : Q) :
    encode (binaryEmbed s) A f + change c v z =
      encode (binaryEmbed s) (A + Pi.single c v)
        (f + Pi.single c (z - binaryEmbed s ⬝ᵥ v)) := by
  refine Prod.ext rfl (funext fun j ↦ ?_)
  change binaryEmbed s ⬝ᵥ A j + f j + (Pi.single c z : Body) j =
    binaryEmbed s ⬝ᵥ (A j + (Pi.single c v : Mask) j) +
      (f j + (Pi.single c (z - binaryEmbed s ⬝ᵥ v) : Body) j)
  by_cases hj : j = c
  · subst j
    rw [Pi.single_eq_same,Pi.single_eq_same,Pi.single_eq_same,dotProduct_add]
    abel
  simp [hj]

theorem mean_shift (s : Keys) (f : Body) (F : Test) (c : Pos) (v : Vector) (z : Q) :
    mean s f (shifted F (change c v z)) =
      mean s (f + Pi.single c (z - binaryEmbed s ⬝ᵥ v)) F := by
  simp only [mean,shifted,change_eq]
  exact Fintype.expect_equiv (Equiv.addRight (Pi.single c v : Mask)) _ _ (fun _ ↦ rfl)

def hide (c : Pos) (F : Test) : Test := fun X ↦ do
  let x ← One
  F (X + change c 0 x)

theorem mean_hide (c : Pos) (s : Keys) (f : Body) (F : Test) :
    mean s f (hide c F) = 𝔼 z : Q, mean s (f + Pi.single c z) F := by
  have he (z : Q) : mean s (f + Pi.single c z) F = mean s f (shifted F (change c 0 z)) := by
    rw [mean_shift,dotProduct_zero,sub_zero]
  simp_rw [he]
  simp only [mean,hide,shifted,PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card]
  rw [Finset.expect_comm]

theorem mean_hide_add (c : Pos) (s : Keys) (f : Body) (F : Test) (z : Q) :
    mean s (f + Pi.single c z) (hide c F) = mean s f (hide c F) := by
  rw [mean_hide,mean_hide]
  refine Fintype.expect_equiv (Equiv.addLeft z) _ _ fun y ↦ ?_
  simp only [Equiv.coe_addLeft,add_assoc,Pi.single_add]

theorem mean_hide_hide (c : Pos) (s : Keys) (f : Body) (F : Test) :
    mean s f (hide c (hide c F)) = mean s f (hide c F) := by
  rw [mean_hide]
  simp only [mean_hide_add,Finset.expect_const Finset.univ_nonempty]

def amount (b : Bool) (x : Q) := if b then x else 0

def move (i j : Fin n) (a : ℕ) (b : Bool) (x : Q) : Vector :=
  Pi.single i x + Pi.single j (amount b (2^a))

def guess (i j : Fin n) (c : Pos) (a : ℕ) (F : Test) (b : Bool) : Test :=
  fun X ↦ do
    let x ← One
    F (X + change c (move i j a b x) (amount b x))

def probe (i j : Fin n) (c : Pos) (a : ℕ) (F : Test) : Test := fun X ↦ do
  let b ← coin
  guess i j c a F b X

end

/-! ## Filtering the two possible endpoint values -/

section

variable {n q : ℕ} [NeZero q]
local notation "Pos" => Triangle.Index n
local notation "Keys" => Bits n
local notation "Q" => ZMod q
local notation "Body" => Fin (n.choose 2) → ZMod q
local notation "Test" => BatchTranscript (ZMod q) n (n.choose 2) → ProbComp Bool
local notation "sig" => Triangle.signal (q := q)

noncomputable def delta (i j : Fin n) (a : ℕ) (s : Keys) (b : Bool) (x : Q) :=
  amount b x - binaryEmbed s ⬝ᵥ move i j a b x

theorem mean_guess (i j : Fin n) (c : Pos) (a : ℕ) (s : Keys) (f : Body) (F : Test)
    (b : Bool) :
    mean s f (guess i j c a F b) =
      𝔼 x : Q, mean s (f + Pi.single c (delta i j a s b x)) F := by
  have he (x : Q) :
      mean s (f + Pi.single c (delta i j a s b x)) F =
        mean s f (shifted F (change c (move i j a b x) (amount b x))) :=
    (mean_shift _ _ _ _ _ _).symm
  simp_rw [he]
  simp only [mean,guess,shifted,PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card]
  rw [Finset.expect_comm]

omit [NeZero q] in
theorem correct (i j : Fin n) (h : i < j) (a : ℕ) (s : Keys) (x : Q) :
    delta i j a s (s i) x = sig a s (Triangle.rank i j h) := by
  rw [Triangle.signal_rank]
  cases hi : s i <;> simp [delta,move,amount,dotProduct_add,dotProduct_single,binaryEmbed,hi]

omit [NeZero q] in
theorem wrong (i j : Fin n) (a : ℕ) (s : Keys) :
    Function.Bijective (delta (q := q) i j a s (!(s i))) := by
  cases hi : s i
  · have he : delta (q := q) i j a s true =
        Equiv.subRight (binaryEmbed s j * (2:Q)^a) := by
      funext x
      simp [delta,move,amount,dotProduct_add,dotProduct_single,binaryEmbed,hi]
    rw [show (!false) = true from rfl,he]
    exact Equiv.bijective _
  have he : delta (q := q) i j a s false = Equiv.neg Q := by
    funext x
    simp [delta,move,amount,dotProduct_single,binaryEmbed,hi]
  rw [show (!true) = false from rfl,he]
  exact Equiv.bijective _

theorem fair_coin (b : Bool) (F : Bool → ℝ) :
    (𝔼 x, F x) = (F b + F (!b)) / 2 := by
  rw [Fintype.expect_eq_sum_div_card,Fintype.sum_bool]
  cases b <;> simp [add_comm]

theorem wrong_score (i j : Fin n) (c : Pos) (a : ℕ) (s : Keys) (f : Body) (F : Test) :
    mean s f (guess i j c a F (!(s i))) = mean s f (hide c F) := by
  rw [mean_guess,mean_hide]
  exact Fintype.expect_equiv (Equiv.ofBijective _ (wrong (q := q) i j a s)) _ _ fun _ ↦ rfl

theorem mean_probe (i j : Fin n) (c : Pos) (h : i < j) (hc : Triangle.rank i j h = c)
    (a : ℕ) (s : Keys) (f : Body) (F : Test) :
    mean s f (probe i j c a F) =
      (mean s (f + Pi.single c (sig a s c)) F + mean s f (hide c F)) / 2 := by
  have he : mean s f (probe i j c a F) = 𝔼 b, mean s f (guess i j c a F b) := by
    simp only [mean,probe,PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
      ← Fintype.expect_eq_sum_div_card]
    rw [Finset.expect_comm]
  rw [he,fair_coin (s i),wrong_score,mean_guess]
  simp only [correct i j h,hc,Finset.expect_const Finset.univ_nonempty]

end

/-! ## Removing exactly one product from the challenge -/

section

variable {n q : ℕ} [NeZero q]
local notation "N" => n.choose 2
local notation "Pos" => Triangle.Index n
local notation "Keys" => Bits n
local notation "Q" => ZMod q
local notation "Mask" => Recycle.Table (Recycle.Vec q n) (n.choose 2)
local notation "Body" => Fin (n.choose 2) → ZMod q
local notation "Tri" => BatchTranscript (ZMod q) n (n.choose 2)
local notation "Test" => BatchTranscript (ZMod q) n (n.choose 2) → ProbComp Bool
local notation "One" => ($ᵗ ZMod q)
local notation "sig" => Triangle.signal (q := q)

theorem hide_probe (i j : Fin n) (c : Pos) (h : i < j) (hc : Triangle.rank i j h = c)
    (a : ℕ) (s : Keys) (f : Body) (F : Test) :
    mean s f (hide c (probe i j c a F)) = mean s f (hide c F) := by
  rw [mean_hide]
  simp only [mean_probe i j c h hc,mean_hide_add]
  have he : (𝔼 x : Q, mean s (f + Pi.single c x + Pi.single c (sig a s c)) F) =
      mean s f (hide c F) := by
    rw [mean_hide]
    refine Fintype.expect_equiv (Equiv.addRight (sig a s c)) _ _ fun x ↦ ?_
    simp only [Equiv.coe_addRight,add_assoc,Pi.single_add]
  rw [← Finset.expect_div,Finset.expect_add_distrib,he,Finset.expect_const Finset.univ_nonempty]
  ring

def omitted (a : ℕ) (s : Keys) (c : Pos) : Body :=
  sig a s + Pi.single c (-(sig a s c))

omit [NeZero q] in
theorem omitted_eq (a : ℕ) (s : Keys) (c j : Pos) :
    omitted (q := q) a s c j = if j = c then 0 else sig a s j := by
  by_cases hj : j = c <;> simp [omitted,hj]

theorem step_at (i j : Fin n) (c : Pos) (h : i < j) (hc : Triangle.rank i j h = c)
    (a : ℕ) (s : Keys) (f : Body) (F : Test) :
    mean s (f + sig a s) F - mean s (f + sig a s) (hide c F) =
      2 * (mean s (f + omitted a s c) (probe i j c a F) -
        mean s (f + omitted a s c) (hide c (probe i j c a F))) := by
  have he : f + omitted a s c + Pi.single c (sig a s c) = f + sig a s := by
    rw [omitted,← add_assoc,add_assoc (f + _),← Pi.single_add,neg_add_cancel,Pi.single_zero,add_zero]
  have hh : mean s (f + omitted a s c) (hide c F) = mean s (f + sig a s) (hide c F) := by
    rw [omitted,← add_assoc,mean_hide_add]
  rw [hide_probe i j c h hc,mean_probe i j c h hc,he,hh]
  ring

def ordinary (a : ℕ) (χ : ProbComp Q) (c : Pos) : ProbComp Tri := do
  let s ← $ᵗ Keys
  let e ← ProbComp.sampleIID N χ
  let A ← $ᵗ Mask
  return encode (binaryEmbed s) A (e + omitted a s c)

def random (a : ℕ) (χ : ProbComp Q) (c : Pos) : ProbComp Tri := do
  let X ← ordinary a χ c
  let x ← One
  return X + change c 0 x

noncomputable def signed (a : ℕ) (χ : ProbComp Q) (c : Pos) (F : Test) :=
  score (ordinary a χ c) F - score (random a χ c) F

theorem random_eq (a : ℕ) (χ : ProbComp Q) (c : Pos) (F : Test) :
    score (random a χ c) F = score (ordinary a χ c) (hide c F) := by
  unfold hide
  simp only [score,random,bind_assoc,LawfulMonad.pure_bind]

theorem ordinary_eq (a : ℕ) (χ : ProbComp Q) (c : Pos) (F : Test) :
    score (ordinary a χ c) F =
      𝔼 s, expectation (ProbComp.sampleIID N χ) fun e ↦ mean s (e + omitted a s c) F := by
  simp only [score,ordinary,mean,bind_assoc,LawfulMonad.pure_bind,PartialSearch.event,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]

theorem source_eq (a : ℕ) (χ : ProbComp Q) (F : Test) :
    score (Triangle.source a χ n) F =
      𝔼 s, expectation (ProbComp.sampleIID N χ) fun e ↦ mean s (e + sig a s) F := by
  simp only [score,Triangle.source,mean,bind_assoc,LawfulMonad.pure_bind,PartialSearch.event,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]

theorem step (i j : Fin n) (c : Pos) (h : i < j) (hc : Triangle.rank i j h = c)
    (a : ℕ) (χ : ProbComp Q) (F : Test) :
    score (Triangle.source a χ n) F - score (Triangle.source a χ n) (hide c F) =
      2 * signed a χ c (probe i j c a F) := by
  simp only [signed,random_eq,ordinary_eq,source_eq,← Finset.expect_sub_distrib,
    ← SquaredBias.expectation_sub,Finset.mul_expect,← expectation_const_mul]
  refine Finset.expect_congr rfl fun s _ ↦ congrArg (expectation _) (funext fun f ↦ ?_)
  exact step_at i j c h hc a s f F

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeColumn
