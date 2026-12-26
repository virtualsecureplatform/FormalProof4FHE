import FormalProof4FHE.LWE.GSWOneCircularNativeColumnGap

/-! # One fresh LWE challenge with all other quadratic hints -/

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

/-! ## Replacing a prefix by uniform responses -/

section

variable {n q : ℕ} [NeZero q]
local notation "N" => n.choose 2
local notation "Pos" => Triangle.Index n
local notation "Keys" => Bits n
local notation "Q" => ZMod q
local notation "Mask" => Recycle.Table (Recycle.Vec q n) (n.choose 2)
local notation "Vector" => Recycle.Vec q n
local notation "Body" => Fin (n.choose 2) → ZMod q
local notation "Tri" => BatchTranscript (ZMod q) n (n.choose 2)
local notation "Test" => BatchTranscript (ZMod q) n (n.choose 2) → ProbComp Bool

def front (t : ℕ) (f : Body) : Tri := (0,fun j ↦ if j.val < t then f j else 0)

def prefixTest (t : ℕ) (F : Test) : Test := fun X ↦ do
  let f ← $ᵗ Body
  F (X + front t f)

omit [NeZero q] in
theorem front_succ (i : Pos) (f : Body) (z : Q) :
    change i 0 z + front i.val f = front (i.val+1) (Function.update f i z) := by
  refine Prod.ext ?_ (funext fun j ↦ ?_)
  · ext r c
    change (Pi.single i (0 : Vector) : Mask) c r + 0 = 0
    simp
  by_cases hj : j = i
  · subst j
    simp [front,change]
  have ht : j.val < i.val + 1 ↔ j.val < i.val := by
    have : j.val ≠ i.val := fun h ↦ hj (Fin.ext h)
    omega
  simp only [front,ht]
  simp [change,hj]

theorem update_mean {X : Type} [Fintype X] [Nonempty X] {r : ℕ}
    (i : Fin r) (F : (Fin r → X) → ℝ) :
    (𝔼 x, 𝔼 z, F (Function.update x i z)) = 𝔼 x, F x := by
  have he : (𝔼 p : (Fin r → X) × X, F (NativeHold.exchangeAt i p).1) =
      𝔼 p : (Fin r → X) × X, F p.1 :=
    Fintype.expect_equiv ⟨NativeHold.exchangeAt i,NativeHold.exchangeAt i,
      NativeHold.exchange_twice i,NativeHold.exchange_twice i⟩ _ _ fun _ ↦ rfl
  simpa only [NativePad.avg_prod,NativeHold.exchangeAt,
    Finset.expect_const Finset.univ_nonempty] using he

theorem prefix_succ (i : Pos) (F : Test) (X : Tri) :
    Pr[= true | hide i (prefixTest i.val F) X].toReal =
      Pr[= true | prefixTest (i.val+1) F X].toReal := by
  simp only [hide,prefixTest,PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card,add_assoc,front_succ]
  rw [Finset.expect_comm]
  exact update_mean i (fun z ↦ Pr[= true | F (X + front (i.val+1) z)].toReal)

theorem score_succ (i : Pos) (F : Test) (P : ProbComp Tri) :
    score P (hide i (prefixTest i.val F)) = score P (prefixTest (i.val+1) F) := by
  simp only [score,PartialSearch.event,prefix_succ]

theorem score_zero (F : Test) (P : ProbComp Tri) :
    score P (prefixTest 0 F) = score P F := by
  have he (f : Body) : front 0 f = 0 := by
    refine Prod.ext rfl (funext fun j ↦ ?_)
    simp [front]
  simp only [score,PartialSearch.event,prefixTest,he,add_zero,expectation_const]

theorem full_at (s : Keys) (f : Body) (F : Test) :
    mean s f (prefixTest N F) = score ($ᵗ Tri) F := by
  have he (z : Body) : front (n := n) N z = (0,z) := by
    refine Prod.ext rfl (funext fun j ↦ ?_)
    simp [front]
  simp only [mean,score,prefixTest,PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card,he,encode,Recycle.batch,Prod.mk_add_mk,add_zero]
  rw [NativePad.avg_prod (X := Matrix (Fin n) (Fin N) Q)]
  refine Fintype.expect_equiv rows _ _ fun A ↦ ?_
  exact Fintype.expect_equiv (Equiv.addLeft (binaryEmbed s ᵥ* rows A + f)) _ _ fun _ ↦ rfl

theorem score_full (a : ℕ) (χ : ProbComp Q) (F : Test) :
    score (Triangle.source a χ n) (prefixTest N F) = score ($ᵗ Tri) F := by
  simp only [source_eq,full_at,expectation_const,Finset.expect_const Finset.univ_nonempty]

end

/-! ## A single uniformly chosen ordinary column -/

section

variable {n q : ℕ} [NeZero q]
local notation "N" => n.choose 2
local notation "Pos" => Triangle.Index n
local notation "Q" => ZMod q
local notation "Tri" => BatchTranscript (ZMod q) n (n.choose 2)
local notation "Test" => BatchTranscript (ZMod q) n (n.choose 2) → ProbComp Bool

noncomputable def pair (c : Pos) : Fin n × Fin n :=
  ((Triangle.covers c).choose,(Triangle.covers c).choose_spec.choose)

theorem pair_spec (c : Pos) :
    ∃ h : (pair c).1 < (pair c).2, Triangle.rank (pair c).1 (pair c).2 h = c :=
  (Triangle.covers c).choose_spec.choose_spec

noncomputable def inspect (a : ℕ) (F : Test) (c : Pos) : Test :=
  probe (pair c).1 (pair c).2 c a (prefixTest c.val F)

theorem transition (a : ℕ) (χ : ProbComp Q) (F : Test) (c : Pos) :
    score (Triangle.source a χ n) (prefixTest c.val F) -
      score (Triangle.source a χ n) (prefixTest (c.val+1) F) =
      2 * signed a χ c (inspect a F c) := by
  obtain ⟨h,hc⟩ := pair_spec c
  rw [← score_succ]
  exact step _ _ c h hc a χ _

theorem identity (a : ℕ) (χ : ProbComp Q) (F : Test) :
    score (Triangle.source a χ n) F - score ($ᵗ Tri) F =
      2 * ∑ c : Pos, signed a χ c (inspect a F c) := by
  let H := fun t ↦ score (Triangle.source a χ n) (prefixTest t F)
  have he := Finset.sum_range_sub' H N
  rw [← Fin.sum_univ_eq_sum_range] at he
  dsimp only [H] at he
  rw [score_zero,score_full] at he
  rw [← he,Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ ↦ transition a χ F c

noncomputable def averageGap (a : ℕ) (χ : ProbComp Q) (F : Test) :=
  |𝔼 c : Pos, signed a χ c (inspect a F c)|

theorem identity_abs (a : ℕ) (χ : ProbComp Q) (F : Test) :
    |score (Triangle.source a χ n) F - score ($ᵗ Tri) F| =
      (2 * (N : ℝ)) * averageGap a χ F := by
  rw [identity,← Fintype.card_mul_expect,← mul_assoc,abs_mul,abs_of_nonneg (by positivity)]
  simp only [averageGap,Triangle.Index,Fintype.card_fin]

end

/-! ## Drawing the ordinary challenge after the hints -/

section

variable {n q : ℕ} [NeZero q]
local notation "N" => n.choose 2
local notation "Pos" => Triangle.Index n
local notation "Keys" => Bits n
local notation "Q" => ZMod q
local notation "Mask" => Recycle.Table (Recycle.Vec q n) (n.choose 2)
local notation "Vector" => Recycle.Vec q n
local notation "Body" => Fin (n.choose 2) → ZMod q
local notation "Tri" => BatchTranscript (ZMod q) n (n.choose 2)
local notation "Test" => BatchTranscript (ZMod q) n (n.choose 2) → ProbComp Bool
local notation "One" => ($ᵗ ZMod q)

def put (c : Pos) (X : Tri) (v : Vector) (u : Q) : Tri :=
  (rows (Function.update (rows.symm X.1) c v), Function.update X.2 c u)

def prepare (a : ℕ) (χ : ProbComp Q) (c : Pos) : ProbComp (Keys × Tri) := do
  let s ← $ᵗ Keys
  let e ← ProbComp.sampleIID N χ
  let A ← $ᵗ Mask
  return (s,put c (encode (binaryEmbed s) A (e + omitted a s c)) 0 0)

def genuine (a : ℕ) (χ : ProbComp Q) (c : Pos) : ProbComp Tri := do
  let p ← prepare a χ c
  let z ← χ
  let v ← $ᵗ Vector
  return put c p.2 v (binaryEmbed p.1 ⬝ᵥ v + z)

def independent (a : ℕ) (χ : ProbComp Q) (c : Pos) : ProbComp Tri := do
  let p ← prepare a χ c
  let v ← $ᵗ Vector
  let u ← One
  return put c p.2 v u

omit [NeZero q] in
theorem inject (a : ℕ) (c : Pos) (s : Keys) (A : Mask) (e : Body) (v : Vector) (z : Q) :
    put c (put c (encode (binaryEmbed s) A (e + omitted a s c)) 0 0) v
      (binaryEmbed s ⬝ᵥ v + z) =
    encode (binaryEmbed s) (Function.update A c v) (Function.update e c z + omitted a s c) := by
  simp only [put,encode,Recycle.batch,Equiv.symm_apply_apply,Function.update_idem]
  refine Prod.ext rfl (funext fun j ↦ ?_)
  have hvec (B : Mask) (i : Pos) : (binaryEmbed s ᵥ* rows B) i = binaryEmbed s ⬝ᵥ B i := rfl
  by_cases hj : j = c
  · subst j
    simp [omitted_eq,hvec]
  simp [hvec,hj]

theorem refresh (χ : ProbComp Q) (c : Pos) (f : Body → Mask → ℝ) :
    (expectation (ProbComp.sampleIID N χ) fun e ↦ 𝔼 A, expectation χ fun z ↦ 𝔼 v,
      f (Function.update e c z) (Function.update A c v)) =
    expectation (ProbComp.sampleIID N χ) fun e ↦ 𝔼 A, f e A := by
  simp only [← HelperEntropy.exchange χ]
  have he (e : Body) := update_mean c (f e)
  simp only [he]
  exact NativeHold.refresh_error χ c (fun e ↦ 𝔼 A, f e A)

theorem genuine_score (a : ℕ) (χ : ProbComp Q) (c : Pos) (F : Test) :
    score (genuine a χ c) F = score (ordinary a χ c) F := by
  simp only [score,genuine,prepare,ordinary,bind_assoc,LawfulMonad.pure_bind,inject,
    PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  refine Finset.expect_congr rfl fun s _ ↦ ?_
  exact refresh χ c fun e A ↦
    Pr[= true | F (encode (binaryEmbed s) A (e + omitted a s c))].toReal

omit [NeZero q] in
theorem put_add (c : Pos) (X : Tri) (v : Vector) (u z : Q) :
    put c X v u + change c 0 z = put c X v (u + z) := by
  refine Prod.ext ?_ (funext fun j ↦ ?_)
  · ext r j
    change Function.update (rows.symm X.1) c v j r + (Pi.single c (0 : Vector) : Mask) j r =
      Function.update (rows.symm X.1) c v j r
    simp
  by_cases hj : j = c <;> simp [put,change,hj]

theorem hide_put (c : Pos) (X : Tri) (v : Vector) (u : Q) (F : Test) :
    Pr[= true | hide c F (put c X v u)].toReal =
      𝔼 z : Q, Pr[= true | F (put c X v z)].toReal := by
  simp only [hide,PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card,put_add]
  exact Fintype.expect_equiv (Equiv.addLeft u) _ _ fun _ ↦ rfl

theorem independent_score (a : ℕ) (χ : ProbComp Q) (c : Pos) (F : Test) :
    score (independent a χ c) F = score (random a χ c) F := by
  rw [random_eq,← genuine_score]
  simp only [score,independent,genuine,bind_assoc,LawfulMonad.pure_bind,PartialSearch.event,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card,hide_put,
    expectation_const]

noncomputable def advantage (a : ℕ) (χ : ProbComp Q) (D : Pos → Test) :=
  |𝔼 c, (score (genuine a χ c) (D c) - score (independent a χ c) (D c))|

theorem advantage_eq (a : ℕ) (χ : ProbComp Q) (F : Test) :
    advantage a χ (inspect a F) = averageGap a χ F := by
  simp only [advantage,averageGap,signed,genuine_score,independent_score]

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeColumn
