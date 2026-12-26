import FormalProof4FHE.LWE.GSWOneCircularNativeResizeBound

/-! # Extending binary LWE to polynomially many samples at intermediate noise -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeExtend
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
open NativeResize (liftTest gates movement)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

variable (k : ℕ) {m d : ℕ}
local notation "N" => dimension k
local notation "M" => count k
local notation "q" => modulus k
local notation "W" => width k
local notation "B" => narrowPrecision k
local notation "Ks" => Bits d
local notation "Sample" => BatchTranscript (ZMod (modulus k)) d m
local notation "Reader" => BatchTranscript (ZMod (modulus k)) d m → ProbComp Bool
local notation "Wires" => batch (modulus k) d m (width k)
local notation "smallTest" => batch (modulus k) d (count k) (width k)
local notation "col" => Recycle.Col (modulus k) d
local notation "vec" => Recycle.Vec (modulus k) d
local notation "half" => (1/2:ℝ)^k

/-- Expand one narrow batch to a polynomial number of samples.
The new error radius is still much smaller than the fresh GSW radius. -/
def medium (i : ℕ) := UniformInterval.sample (modulus i) (radius i) (retries i)

theorem medium_bound (e : ZMod q) (he : e ∈ support (medium k)) :
    (LatticeCrypto.centeredRepr e).natAbs ≤ radius k :=
  UniformInterval.sample_support_centered_bound _ _ _ _ he

noncomputable def overhead (L P : Polynomial ℕ) :=
  let t : Polynomial ℕ := (Polynomial.X+1)^2
  let a := t*(4*t+2)
  (size+1)*L*t*(rowPolynomial*a+a)+P

theorem overhead_eval (L P : Polynomial ℕ) :
    (overhead L P).eval k = gates N M (L.eval k) W W + P.eval k := by
  simp only [overhead,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,
    Polynomial.eval_one,Polynomial.eval_ofNat,size_eq,rowPolynomial_eval]
  rfl

theorem compile (hd : d ≤ N) (L P : Polynomial ℕ) (hm : m ≤ L.eval k) {F : Reader}
    (hf : Mixture Wires F (P.eval k)) :
    Mixture smallTest (liftTest 1 (medium k) F) ((overhead L P).eval k) := by
  have hx : Mixture (batch q d m (0+W)) F (P.eval k) := by rwa [zero_add]
  have h := NativeResize.mixture (r := M) (l := 0) rfl (show q = 2^W by unfold modulus; rfl)
    (one_mul q).symm (medium k) hx
  rw [zero_add] at h
  obtain ⟨I,hI,p,f,hp,hs,hg,he⟩ := h
  refine ⟨I,hI,p,f,hp,hs,?_,he⟩
  intro i
  apply (hg i).budget
  rw [overhead_eval]
  unfold gates
  gcongr

noncomputable def loss (L : Polynomial ℕ) :=
  Reduction.loss (L.eval k) (radius k) (retries k) (movement N M 1 B)

noncomputable def movementPoly : Polynomial ℕ :=
  1 + rowPolynomial * (Polynomial.X+1)^4 + size

theorem movement_eval : movementPoly.eval k = movement N M 1 B := by
  simp only [movementPoly,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,
    Polynomial.eval_one,size_eq,rowPolynomial_eval,movement,one_mul,mul_one,count,narrowPrecision,scale]

theorem loss_bound (L : Polynomial ℕ) :
    loss k L ≤ ((L.eval k : ℕ) : ℝ) * (((movementPoly.eval k : ℕ) : ℝ) * half + (half+half)) := by
  unfold loss Reduction.loss
  rw [movement_eval]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  refine add_le_add ?_ ?_
  · rw [div_pow,one_pow,mul_one_div]
    apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
    have h : 2^k ≤ radius k := Nat.pow_le_pow_right (by decide) (Nat.le_succ k)
    exact le_trans (by exact_mod_cast h : (2:ℝ)^k ≤ radius k)
      (by linarith [Nat.cast_nonneg (α := ℝ) (radius k)])
  rw [← two_mul]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (show k ≤ retries k by
      change k ≤ (k+1)^2
      nlinarith)) (by norm_num)

theorem loss_small (L : Polynomial ℕ) : negligible (fun i ↦ ENNReal.ofReal (loss i L)) := by
  have hh := DiscreteGaussianTail.half_pow_negligible
  refine negligible_of_le ?_ (scaled L (negligible_ofReal_add (scaled movementPoly hh)
    (negligible_ofReal_add hh hh)))
  exact fun i ↦ ENNReal.ofReal_le_ofReal (loss_bound i L)

/-! ## Reusing subset sums for the larger batch -/

noncomputable def hashCost (L : Polynomial ℕ) := ((L.eval k : ℕ) : ℝ) * half

theorem hash_bound (L : Polynomial ℕ) (hm : m ≤ L.eval k) {x : ℕ} (h : x ≤ q^(N+1)) :
    Recycle.cost M m x ≤ hashCost k L := by
  have hh : x * 2^(2*k) ≤ 2^M := by
    refine (Nat.mul_le_mul_right _ h).trans ((masking_cardinality_margin k).trans ?_)
    apply Nat.pow_le_pow_right (by decide)
    unfold count errorCount
    omega
  have hu : (x:ℝ) * (2:ℝ)^(2*k) ≤ 2^M := by exact_mod_cast hh
  unfold hashCost Recycle.cost
  refine mul_le_mul (Nat.cast_le.mpr hm) ?_ (by positivity) (by positivity)
  apply le_trans (div_le_self (Real.sqrt_nonneg _) (by norm_num : (1:ℝ) ≤ 2))
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  rw [← pow_mul,mul_comm k 2,div_pow,one_pow,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact hu

theorem hash_small (L : Polynomial ℕ) :
    negligible (fun i ↦ ENNReal.ofReal (hashCost i L)) :=
  scaled L DiscreteGaussianTail.half_pow_negligible

noncomputable def deviation (F : Reader) (s : Ks) :=
  |score (Tangent.Twin.fixed (medium k) m s) F - score ($ᵗ Sample) F|

noncomputable def minor (F : Reader) (s : Ks) :=
  |score (Tangent.Twin.fixed (narrow k) M s) (liftTest 1 (medium k) F) -
    score ($ᵗ BatchTranscript (ZMod (modulus k)) d (count k)) (liftTest 1 (medium k) F)|

theorem lift_bound (hd : d ≤ N) (L : Polynomial ℕ) (hm : m ≤ L.eval k) (F : Reader) (s : Ks) :
    deviation k F s ≤ (loss k L + hashCost k L) + (minor k F s + hashCost k L) := by
  have hr := NativeResize.real (r := M) (one_mul q).symm (radius k) (retries k) F s
    (narrow k) B (narrow_support_bound k)
  have hu := NativeResize.uniform (n := d) (r := M) (one_mul q).symm (medium k) F
  have ha : Fintype.card vec ≤ q^(N+1) := by
    rw [Fintype.card_fun,Fintype.card_fin,ZMod.card]
    exact Nat.pow_le_pow_right (NeZero.pos q) (hd.trans (Nat.le_succ _))
  have hb : Fintype.card col ≤ q^(N+1) := by
    rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,ZMod.card,← pow_succ]
    exact Nat.pow_le_pow_right (NeZero.pos q) (Nat.succ_le_succ hd)
  have hx : Reduction.loss m (radius k) (retries k) (movement d M 1 B) ≤ loss k L := by
    unfold loss Reduction.loss movement
    gcongr
  rw [abs_sub_comm] at hr
  exact (abs_sub_le _ _ _).trans (add_le_add (hr.trans (add_le_add hx (hash_bound k L hm ha)))
    ((abs_sub_le _ _ _).trans (add_le_add le_rfl (hu.trans (hash_bound k L hm hb)))))

/-- The same bound works for any requested number of samples up
to L(k), with a polynomial-size label of the secret. -/
theorem labeled (dims : ℕ → ℕ) (hd : ∀ i, dims i ≤ dimension i)
    (hl : Hard dims) (L P J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ i m, m ≤ L.eval i → ∀ (A : Type) [Fintype A], Fintype.card A ≤ J.eval i →
        ∀ (z : Bits (dims i) → A)
          (F : A → BatchTranscript (ZMod (modulus i)) (dims i) m → ProbComp Bool),
          (∀ l, Mixture (batch (modulus i) (dims i) m (width i)) (F l) (P.eval i)) →
          (𝔼 s, deviation i (F (z s)) s) ≤ ε i := by
  obtain ⟨ε,he,h⟩ := NativeBlock.short_secure dims hl (overhead L P) J
  refine ⟨_,negligible_ofReal_add (negligible_ofReal_add (loss_small L) (hash_small L))
    (negligible_ofReal_add he (hash_small L)),?_⟩
  intro i m hm A hA hJ z F hf
  have ha := h _ A hJ z (fun l ↦ liftTest 1 (medium i) (F l))
    (fun l ↦ compile i (hd i) L P hm (hf l))
  refine (Finset.expect_le_expect
    (s := Finset.univ) (fun s _ ↦ lift_bound i (hd i) L hm (F (z s)) s)).trans ?_
  simp only [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty]
  exact add_le_add le_rfl (add_le_add ha le_rfl)

theorem secure_at (dims : ℕ → ℕ) (hd : ∀ i, dims i ≤ dimension i)
    (hl : Hard dims) (L P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ i m, m ≤ L.eval i →
        ∀ (F : BatchTranscript (ZMod (modulus i)) (dims i) m → ProbComp Bool),
          Mixture (batch (modulus i) (dims i) m (width i)) F (P.eval i) →
          (𝔼 s, deviation i F s) ≤ ε i := by
  obtain ⟨ε,he,h⟩ := labeled dims hd hl L P 1
  exact ⟨ε,he,fun i m hm F hf ↦ h i m hm Unit (by simp) (fun _ ↦ ())
    (fun _ ↦ F) (fun _ ↦ hf)⟩

theorem secure (hl : Hard dimension) (L P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ i m, m ≤ L.eval i →
        ∀ (F : BatchTranscript (ZMod (modulus i)) (dimension i) m → ProbComp Bool),
          Mixture (batch (modulus i) (dimension i) m (width i)) F (P.eval i) →
          (𝔼 s, deviation i F s) ≤ ε i :=
  secure_at dimension (fun _ ↦ le_rfl) hl L P

end FormalProof4FHE.LWE.GSWOneCircular.NativeExtend
