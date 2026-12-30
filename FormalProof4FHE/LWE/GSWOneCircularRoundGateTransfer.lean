import FormalProof4FHE.LWE.GSWOneCircularRoundLawComparison

/-! # Simulating an encrypted NAND by a gate at a smaller modulus -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.RoundGate
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment TFHE.NoiseBounds
open FreeSet (aux)
open OnePairPhase (Cost)
open GateResample (risk)
open RefreshStep (Near liftBit value)
open Finset
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open UniversalShuffle (integrate)
open DigitRound (roundTable tally chop jitter)
open HelperEntropy (high)

/-! ## A lower-modulus NAND with the exact lifted output error -/

section

variable (k : ℕ)
local notation "Ks" => Bits (aux k)
local notation "Ys" => Fin (Nat.choose (aux k) 2) → ZMod (modulus (FreeSet.index k))
local notation "Tr" => IntervalTriangle.Table k
local notation "d" => aux k
local notation "n" => Nat.choose (aux k) 2
local notation "p" => modulus (FreeSet.index k)
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "Row" => (Fin (aux k) → ZMod (modulus (FreeSet.index k))) × ZMod (modulus (FreeSet.index k))
local notation "Map" => IntervalTriangle.Table k → (Fin (aux k) → ZMod (modulus (FreeSet.index k))) ×
  ZMod (modulus (FreeSet.index k))
local notation "Pair" => Bool × Bool
local notation "mag" => LatticeCrypto.centeredRepr

variable {u v : ℕ} [NeZero u] [NeZero v]
local notation "Small" => BatchTranscript (ZMod v) (aux k) (Nat.choose (aux k) 2)
local notation "Down" => BatchTranscript (ZMod v) (aux k) (Nat.choose (aux k) 2) →
  (Fin (aux k) → ZMod v) × ZMod v
local notation "SmallRow" => (Fin (aux k) → ZMod v) × ZMod v
local notation "Rnd" => (Fin (Nat.choose (aux k) 2) → ZMod (modulus (FreeSet.index k))) ×
  Matrix (Fin (aux k)) (Fin (Nat.choose (aux k) 2)) (ZMod u)

def messages (v : ℕ) (a b : Col) (z : Pair) (i : Col) : ZMod v :=
  if i = a then liftBit v z.1 else if i = b then liftBit v z.2 else 0

noncomputable def miss (e : ℕ) (s : Ks) (b : Bool) (x : SmallRow) : ℝ :=
  if Near s x (liftBit v b) e then 0 else 1

noncomputable def localError (a b : Col) (u : ℕ) [NeZero u] (e : ℕ)
    (V : Down) (s : Ks) (z : Pair) :=
  expectation (RoundLaw.fresh s (messages k v a b z) u) fun X ↦
    miss k e s (FreshNand.nand z) (V X)

noncomputable def failure (a b : Col) (u : ℕ) [NeZero u] (e : ℕ)
    (V : Down) := 𝔼 s, 𝔼 z, localError k a b u e V s z

def project (v : ℕ) (T : Rnd) (X : Tr) : BatchTranscript (ZMod v) d n :=
  roundTable v T.2 (jitter d u T.1) X

def expand (hp : p = u*v) (x : SmallRow) : Row :=
  (high hp ∘ x.1,high hp x.2)

def circuit (hp : p = u*v) (V : Down) (T : Rnd) : Map :=
  fun X ↦ expand k hp (V (project k v T X))

omit [NeZero u] in
theorem weight (hp : p = u*v) (hv : v = 2*(v/2)) (b : Bool) :
    high hp (liftBit v b) = liftBit p b := by
  have he : p/2 = u*(v/2) := by
    calc
      _ = u*v/2 := by rw [← hp]
      _ = u*(2*(v/2))/2 := congrArg (fun l ↦ u*l/2) hv
      _ = u*(v/2) := by rw [Nat.mul_left_comm,Nat.mul_div_cancel_left _ (by decide)]
  cases b <;> simp [liftBit,DigitRound.high_nat,he]

omit [NeZero u] in
theorem mark (hp : p = u*v) (hv : v = 2*(v/2)) (a b : Col) (z : Pair) :
    high hp ∘ messages k v a b z = FreshNand.mark k a b z := by
  funext j
  simp only [Function.comp_apply,messages,FreshNand.mark]
  split_ifs <;> simp only [weight k hp hv,map_zero]

theorem exact_error (hp : p = u*v) (hv : v = 2*(v/2))
    (e : ℕ) (s : Ks) (b : Bool) (x : SmallRow) :
    GateResample.miss k (u*e) s b (expand k hp x) = miss k e s b x := by
  have he : value s (expand k hp x) - liftBit p b = high hp (value s x - liftBit v b) := by
    simp only [expand,value,map_sub,DigitMix.dot_high,weight k hp hv]
  have hi : GateResample.Good k (u*e) s b (expand k hp x) ↔ Near s x (liftBit v b) e := by
    rw [GateResample.Good,Near,Near,he,DigitMix.high_exact]
    exact Nat.mul_le_mul_left_iff (NeZero.pos u)
  simp only [GateResample.miss,miss,hi]

theorem supported (a b : Col) (m : ℕ) (f : Ys) (hf : f ∈ support
    (GateResample.drawErrors p m m a b)) (i : Col) :
    (mag (f i)).natAbs ≤ m := by
  simp only [GateResample.drawErrors,ite_self] at hf
  have h := FiniteProduct.mem_support_fin_mOfFn_apply _ _ f hf i
  simp only [UniformInterval.draw,support_map,Set.mem_image] at h
  obtain ⟨j,_,he⟩ := h
  rw [← he]
  exact UniformInterval.value_centered_bound p m j

theorem fixed (hp : p = u*v) (hv : v = 2*(v/2)) (a b : Col) (m e : ℕ)
    (V : Down) (s : Ks) (z : Pair) :
    (expectation (RoundLaw.coins p u d n) fun T ↦
      GateResample.localRisk k a b m m (u*e) (circuit k hp V T) s z) ≤
    localError k a b u e V s z + RoundLaw.price n u m := by
  have hF (X : Small) : |miss k e s (FreshNand.nand z) (V X)| ≤ 1 := by
    unfold miss
    split <;> norm_num
  have h := RoundLaw.compare hp s (messages k v a b z)
    (GateResample.drawErrors p m m a b) m (supported k a b m)
    (fun X ↦ miss k e s (FreshNand.nand z) (V X)) hF
  rw [mark k hp hv] at h
  simp only [GateResample.localRisk,circuit,exact_error k hp hv]
  exact h

theorem transfer (hp : p = u*v) (hv : v = 2*(v/2)) (a b : Col) (m e : ℕ)
    (V : Down) :
    ∃ T : Rnd, risk k a b m m (u*e) (circuit k hp V T) ≤
      failure k a b u e V + RoundLaw.price n u m := by
  obtain ⟨T,hT⟩ := LevelAverage.below (RoundLaw.coins p u d n)
    (fun T ↦ risk k a b m m (u*e) (circuit k hp V T))
  refine ⟨T,hT.trans ?_⟩
  unfold GateResample.risk failure
  rw [RoundLaw.reverse]
  simp_rw [RoundLaw.reverse]
  have ht := Finset.expect_le_expect (s := (univ : Finset Ks)) fun s _ ↦
    Finset.expect_le_expect (s := (univ : Finset Pair)) fun z _ ↦ fixed k hp hv a b m e V s z
  simpa only [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty] using ht

theorem increase (a b : Col) (m : ℕ) {e l : ℕ} (he : e ≤ l) (V : Map) :
    risk k a b m m l V ≤ risk k a b m m e V := by
  unfold GateResample.risk GateResample.localRisk
  refine expect_le_expect fun s _ ↦ expect_le_expect fun z _ ↦ integrate _ fun X ↦ ?_
  unfold GateResample.miss
  have hc : GateResample.Good k e s (FreshNand.nand z) (V X) →
      GateResample.Good k l s (FreshNand.nand z) (V X) := fun h ↦ Nat.le_trans h he
  by_cases h : GateResample.Good k e s (FreshNand.nand z) (V X)
  · simp only [ite_eq_left h,ite_eq_left (hc h),le_refl]
  rw [ite_eq_right h]
  split <;> norm_num

end

/-! ## Bit selection and a fixed public addition in every word -/

section

variable (k : ℕ)
local notation "Tr" => IntervalTriangle.Table k
local notation "d" => aux k
local notation "n" => Nat.choose (aux k) 2
local notation "w" => width (FreeSet.index k)
local notation "p" => modulus (FreeSet.index k)
local notation "W" => IntervalTriangle.signals k
local notation "I" => Fin (aux k)
local notation "Q₀" => Polynomial.eval k (IntervalCover.Circuit.Gates.Decode.queryPoly 0)
local notation "Stamp" => IntervalTriangle.Table k → ZMod (modulus (FreeSet.index k))

variable {u v : ℕ} [NeZero u] [NeZero v]
local notation "Small" => BatchTranscript (ZMod v) (aux k) (Nat.choose (aux k) 2)
local notation "Down" => BatchTranscript (ZMod v) (aux k) (Nat.choose (aux k) 2) →
  (Fin (aux k) → ZMod v) × ZMod v
local notation "Rnd" => (Fin (Nat.choose (aux k) 2) → ZMod (modulus (FreeSet.index k))) ×
  Matrix (Fin (aux k)) (Fin (Nat.choose (aux k) 2)) (ZMod u)

def Size (l : ℕ) (V : Down) (r : ℕ) :=
  (∀ i : I, Has (batch v d n l) l (fun X ↦ (V X).1 i) r) ∧
    Has (batch v d n l) l (fun X ↦ (V X).2) r

variable {l j r : ℕ}

omit [NeZero u] [NeZero v] in
theorem cut (hu : u = 2^j) (hv : v = 2^l) (hw : w = j+l)
    {f : Stamp} (hf : Has W w f r) :
    Has W l (fun X ↦ chop u v (f X)) r := by
  refine (hf.series (Builds.wires ?_)).budget (by omega)
  rintro _ ⟨i,rfl⟩
  have h₁ := i.isLt
  have h₂ : i.val+j < w := by omega
  refine ⟨⟨i.val+j,h₂⟩,?_⟩
  funext X
  simp only [Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.word,BitVec.getLsbD_ofNat,
    chop,ZMod.val_natCast,hv,hu,Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow,
    decide_eq_true h₁,decide_eq_true h₂,Bool.true_and]

theorem lift_word (hu : u = 2^j) (hv : v = 2^l) (hw : w = j+l)
    (hp : p = u*v) {f : Tr → ZMod v} (hf : Has W l f r) :
    Has W w (fun X ↦ high hp (f X)) r := by
  rw [hw]
  simpa only [ZMod.val_zero,Nat.cast_zero,zero_add] using!
    HelperEntropy.join_has hu hv hp (0 : ZMod u) hf

omit [NeZero u] [NeZero v] in
theorem prepare (hu : u = 2^j) (hv : v = 2^l) (hw : w = j+l) (T : Rnd) :
    BatchSize W l (project k v T) (adder w) := by
  have hp : p = 2^w := by unfold modulus; rfl
  have ht := NandWires.input_at k (Set.Subset.refl W)
  constructor
  · intro i c
    have he := plus hp (ht.mask i c) (constant (HelperEntropy.low p T.2 i c))
    simpa only [zero_add] using! cut k hu hv hw he
  intro c
  have he := plus hp (ht.body c) (constant (tally p T.2 c + jitter d u T.1 c))
  have hx := cut k hu hv hw he
  simpa only [project,roundTable,Function.comp_apply,Pi.add_apply,add_assoc,zero_add] using! hx

noncomputable def fee (P : Polynomial ℕ) := queryPoly 0 * LevelAverage.price + P

theorem build (hu : u = 2^j) (hv : v = 2^l) (hw : w = j+l) (hp : p = u*v)
    (V : Down) (T : Rnd) (P : Polynomial ℕ) (hs : Size k l V (P.eval k)) :
    Cost k (circuit k hp V T) ((fee P).eval k) := by
  have hc : Builds W (pull (project k v T) (batch v d n l))
      (Q₀ * LevelAverage.price.eval k) := by
    refine (bundle (prepare k hu hv hw T)).budget ?_
    refine le_trans ?_ (OnePairPhase.work k _)
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (LevelAverage.price_bound k)
  have ha {f : Small → ZMod v} (h : Has (batch v d n l) l f (P.eval k)) :
      Has W w (fun X ↦ high hp (f (project k v T X))) ((fee P).eval k) := by
    refine lift_word k hu hv hw hp (f := fun X ↦ f (project k v T X)) ?_
    simpa only [fee,Polynomial.eval_add,Polynomial.eval_mul,Has,pull,
      Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.wires,
      ← Set.range_comp,Function.comp_def] using! hc.series (h.subst (project k v T))
  exact ⟨fun i ↦ ha (f := fun X ↦ (V X).1 i) (hs.1 i),ha (f := fun X ↦ (V X).2) hs.2⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.RoundGate
