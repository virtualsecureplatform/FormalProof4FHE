import FormalProof4FHE.LWE.GSWOneCircularIntervalDepthParameters

/-! # Binary LWE at a subpolynomial block size -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.IntervalDepth
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)

open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix
  (atRoot grows poly_mono)
open NativeBlock (Price pad pad_gate pad_real pad_fair)
open NativeResize (gates movement liftTest)
open IntervalCover (radiusAt noise)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open Tangent.Clique.Direct.Flip.Original (size size_eq)

/-! ## A free binary LWE block at any fixed reduction depth -/

section

variable (t k : ℕ) (d : ℕ → ℕ)
local notation "j" => idx t k
local notation "D" => d (idx t k)
local notation "M" => count k
local notation "R" => count (idx t k)
local notation "V" => modulus (idx t k)
local notation "q" => modulus k
local notation "w" => width (idx t k)
local notation "W" => width k
local notation "B" => narrowPrecision (idx t k)
local notation "U" => (2 : ℕ)^(width k - width (idx t k))
local notation "SmallBatch" => BatchTranscript (ZMod (modulus (idx t k))) (d (idx t k)) (count (idx t k))
local notation "BigBatch" => BatchTranscript (ZMod (modulus k)) (d (idx t k)) (count k)
local notation "Reader" => BatchTranscript (ZMod (modulus k)) (d (idx t k)) (count k) → ProbComp Bool

theorem compile (hd : D ≤ dimension j) (hk : j ≤ k) (P : Polynomial ℕ)
    {F : Reader} (hf : Mixture (batch q D M W) F (P.eval k)) :
    Mixture (batch V D R w) (liftTest U (noise k) F) ((budget t (NativeResize.overhead P)).eval j) := by
  have h : w ≤ W := Nat.pow_le_pow_left (Nat.succ_le_succ hk) _
  have hh : Mixture (batch q D M (W-w+w)) F (P.eval k) := by rwa [Nat.sub_add_cancel h]
  have hm := NativeResize.mixture (r := R) (l := W-w) rfl (show V = 2^w by unfold modulus; rfl)
    (split_modulus t k hk) (noise k) hh
  rw [Nat.sub_add_cancel h] at hm
  have hc : gates D R M w W + P.eval k ≤ (budget t (NativeResize.overhead P)).eval j := by
    refine le_trans ?_ (gate_bound t k hk P)
    unfold gates
    gcongr
  obtain ⟨I,hI,p,f,hp,hs,hg,he⟩ := hm
  exact ⟨I,hI,p,f,hp,hs,fun i ↦ (hg i).budget hc,he⟩

noncomputable def deviation (F : Reader) (s : Bits D) :=
  |score (Tangent.Twin.fixed (noise k) M s) F - score ($ᵗ BigBatch) F|

noncomputable def minor (F : Reader) (s : Bits D) :=
  |score (Tangent.Twin.fixed (narrow j) R s) (liftTest U (noise k) F) -
    score ($ᵗ SmallBatch) (liftTest U (noise k) F)|

theorem compare (hd : D ≤ dimension j) (hk : j ≤ k) (F : Reader) (s : Bits D) :
    deviation t k d F s ≤ (loss t k + hashCost t k) + (minor t k d F s + hashCost t k) := by
  have hr := NativeResize.real (r := R) (split_modulus t k hk) (radiusAt k) (retries k) F s
    (narrow j) B (narrow_support_bound j)
  have hu := NativeResize.uniform (r := R) (split_modulus t k hk) (noise k) F
  have ha : Fintype.card (Recycle.Vec V D) ≤ V^(dimension j+1) := by
    rw [Fintype.card_fun,Fintype.card_fin,ZMod.card]
    exact Nat.pow_le_pow_right (NeZero.pos V) (by omega)
  have hb : Fintype.card (Recycle.Col V D) ≤ V^(dimension j+1) := by
    rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,ZMod.card,← pow_succ]
    exact Nat.pow_le_pow_right (NeZero.pos V) (by omega)
  have hl : Reduction.loss M (radiusAt k) (retries k) (movement D R U B) ≤
      loss t k := by
    unfold loss Reduction.loss movement
    gcongr
  rw [abs_sub_comm] at hr
  exact (abs_sub_le _ _ _).trans (add_le_add (hr.trans (add_le_add hl (hash_bound t k ha)))
    ((abs_sub_le _ _ _).trans (add_le_add le_rfl (hu.trans (hash_bound t k hb)))))

theorem labeled (hd : ∀ i, d i ≤ dimension i) (hl : Hard d) (P J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (L : Type) [Fintype L], Fintype.card L ≤ J.eval i →
        ∀ (z : Bits (d (idx t i)) → L)
          (F : L → BatchTranscript (ZMod (modulus i)) (d (idx t i)) (count i) → ProbComp Bool),
          (∀ l, Mixture (batch (modulus i) (d (idx t i)) (count i) (width i))
            (F l) (P.eval i)) →
          (𝔼 s, deviation t i d (F (z s)) s) ≤ ε i := by
  let A := budget t J
  obtain ⟨ε,he,h⟩ := NativeBlock.short_secure d hl (budget t (NativeResize.overhead P)) A
  refine ⟨_,negligible_ofReal_add (negligible_ofReal_add (loss_small t) (hash_small t))
    (negligible_ofReal_add (keep t he) (hash_small t)),?_⟩
  filter_upwards [below t] with i hi
  intro L hL hJ z F hf
  have hj : J.eval i ≤ A.eval (idx t i) := budget_le t i J
  have ha := h _ L (hJ.trans hj) z (fun l ↦ liftTest (2^(width i - width (idx t i))) (noise i) (F l))
    (fun l ↦ compile t i d (hd _) hi P (hf l))
  refine (Finset.expect_le_expect (s := Finset.univ)
    (fun s _ ↦ compare t i d (hd _) hi (F (z s)) s)).trans ?_
  simp only [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty]
  exact add_le_add le_rfl (add_le_add ha le_rfl)

theorem pricing (hd : ∀ i, d i ≤ dimension i) (hl : Hard d) (P J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, 0 ≤ ε i ∧
        Price i (noise i) (d (idx t i)) (P.eval i) (J.eval i) (ε i) := by
  obtain ⟨ε,he,h⟩ := labeled t d hd hl (queryPoly P) J
  refine ⟨fun i ↦ max (ε i) 0,?_,?_⟩
  · simpa using he
  filter_upwards [h] with i hi
  refine ⟨le_max_right _ _,?_⟩
  intro e b L hL hj z F hf
  have hu := hi L hj z (fun l ↦ pad i e b (F l)) (fun l ↦ pad_gate i e b _ P (hf l))
  refine le_trans (le_of_eq (Finset.expect_congr rfl ?_)) (hu.trans (le_max_left _ _))
  intro a _
  exact congrArg abs (congrArg₂ (· - ·) (pad_real i (noise i) e b a (F (z a)))
    (pad_fair i e b (F (z a))))

end

/-! ## One choice of block size for all polynomial circuit bounds -/

section

open scoped Topology
open Switch.Slice.Separate.Cube.Adaptive.Threshold.Edges.Flux.Hadamard.Tagged.Reindexed
open Mixed.Erase.Packing.Random.Grid.Sweep.Growing (schedule)

def blockSize (c i : ℕ) := dimension (idx (5*c+1) i)

def Priced (D : ℕ → ℕ) :=
  ∀ P J : Polynomial ℕ, ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
    ∀ᶠ i in atTop, 0 ≤ ε i ∧ Price i (noise i) (D i) (P.eval i) (J.eval i) (ε i)

structure Valid (D : ℕ → ℕ) : Prop where
  grows : Tendsto D atTop atTop
  small : ∀ b : ℕ, ∀ᶠ i in atTop, (2*D i)^b ≤ i
  priced : Priced D

theorem uniform_rate {e : ℕ → ℝ} (he : negligible (fun i ↦ ENNReal.ofReal (e i))) (b : ℕ) :
    ∀ᶠ i : ℕ in atTop, (i:ℝ)^b * max (e i) 0 ≤ 1 / ((i:ℝ)+1) := by
  have hn : negligible (fun i ↦ ENNReal.ofReal (max (e i) 0)) := by simpa using he
  have ht := (negligible_ofReal_iff (fun i ↦ le_max_right (e i) 0)).mp hn (b+1)
  filter_upwards [ht.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num)),
    eventually_ge_atTop 1] with i hi hi'
  change (i:ℝ)^(b+1) * max (e i) 0 < 1/2 at hi
  have hm : 1 ≤ (i:ℝ) := by exact_mod_cast hi'
  apply le_of_mul_le_mul_left _ (show 0 < (i:ℝ) by linarith)
  rw [pow_succ',mul_assoc] at hi
  refine hi.le.trans ?_
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith

theorem growing (hl : Hard dimension) : ∃ D : ℕ → ℕ, Valid D := by
  let _ : Countable (Polynomial ℕ) :=
    (AddMonoidAlgebra.coeff_injective.comp (Polynomial.toFinsuppIso (R := ℕ)).injective).countable
  choose ε he hs using fun c ↦ pricing (5*c+1) dimension (fun _ ↦ le_rfl) hl
  let Q₀ := fun (x : Polynomial ℕ × Polynomial ℕ × ℕ) (c i : ℕ) ↦
    c ≤ blockSize c i ∧ (2*blockSize c i)^c ≤ i ∧
    (0 ≤ ε c x.1 x.2.1 i ∧ Price i (noise i) (blockSize c i) (x.1.eval i)
      (x.2.1.eval i) (ε c x.1 x.2.1 i)) ∧
    (i:ℝ)^x.2.2 * max (ε c x.1 x.2.1 i) 0 ≤ 1 / ((i:ℝ)+1)
  have hQ (x c) : ∀ᶠ i in atTop, Q₀ x c i := by
    have hx : 5*c < 2^(5*c+1) := (Nat.lt_succ_self _).trans Nat.lt_two_pow_self
    filter_upwards [(tends (5*c+1)).eventually (eventually_ge_atTop c),few (5*c+1) c hx,
      hs c x.1 x.2.1,uniform_rate (he c x.1 x.2.1) x.2.2] with i hi ha hb hr
    refine ⟨?_,ha,hb,hr⟩
    rw [blockSize,Correction.Worst.Padding.dim_formula]
    have h := Nat.le_self_pow (by decide : 5 ≠ 0) (idx (5*c+1) i + 1)
    omega
  obtain ⟨r,_,ht,h⟩ := schedule Q₀ hQ
  let D := fun i ↦ blockSize (r i) i
  have hD : ∀ᶠ i in atTop, r i ≤ D i ∧ (2*D i)^(r i) ≤ i := by
    filter_upwards [h (0,0,0)] with i hi
    exact ⟨(hi _ le_rfl).1,(hi _ le_rfl).2.1⟩
  refine ⟨D,tendsto_atTop_mono' _ (hD.mono fun _ hi ↦ hi.1) ht,?_,?_⟩
  · intro b
    filter_upwards [hD,ht.eventually (eventually_ge_atTop (b+1))] with i hi hr
    exact (Nat.pow_le_pow_right (show 0 < 2*D i by omega) (by omega)).trans hi.2
  intro P J
  refine ⟨fun i ↦ max (ε (r i) P J i) 0,?_,?_⟩
  · rw [negligible_ofReal_iff (fun i ↦ le_max_right _ _)]
    intro b
    have hu : Tendsto (fun i : ℕ ↦ 1 / ((i:ℝ)+1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_mono
        (fun i : ℕ ↦ show (i:ℝ) ≤ i + 1 by linarith) tendsto_natCast_atTop_atTop)
    refine squeeze_zero' (Eventually.of_forall fun i ↦ mul_nonneg (by positivity)
      (le_max_right _ _)) ?_ hu
    filter_upwards [h (P,J,b)] with i hi
    exact (hi _ le_rfl).2.2.2
  filter_upwards [h (P,J,0)] with i hi
  have hh := (hi _ le_rfl).2.2.1
  rw [max_eq_left hh.1]
  exact hh

end

end FormalProof4FHE.LWE.GSWOneCircular.IntervalDepth
