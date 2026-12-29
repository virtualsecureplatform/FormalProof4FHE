import FormalProof4FHE.LWE.GSWOneCircularOmitChallengeEstimate

/-! # Compiling stored-key tests while reserving the first sample -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.OmitChallenge
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open Extrapolate (score)
open TFHE.NoiseBounds
open NativeTriangle (move)

open NativeTriangle (test correction)

/-! ## Circuits using the other columns as the random seed -/

section

open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open NativeTriangle (raise_size down_size down gates per)
open NativeResize (loadBatch liftTest)
open Recycle (recycle)

section
variable {p u v q t i w r n m : ℕ} [NeZero u]
local notation "U" => ZMod u
local notation "Body" => Fin m → ZMod q
local notation "C" => Recycle.Coins (r-1) m

theorem expand_size (hu : u = 2^t) (hv : v = 2^i) (hi : i ≤ w) (hq : q = u*v)
    (c : C) (L : BatchTranscript U n m) (f : Body) :
    BatchSize (batch p n r w) (t+i)
      (fun X ↦ NativeResize.widen q L (recycle (down v (drop X)) c) f) (r*adder i+adder (t+i)) := by
  have hh : q = 2^(t+i) := by rw [pow_add,← hu,← hv,hq]
  have he := down_size (p := p) (n := n) (r := r) hv hi
  have hs : BatchSize (batch p n r w) i (fun X ↦ down v (drop X)) 0 :=
    ⟨fun x y ↦ he.mask x (skip y),fun y ↦ he.body (skip y)⟩
  have hx := recycled hv hs c
  rw [zero_add] at hx
  have ht := Nat.mul_le_mul_right (adder i) (Nat.sub_le r 1)
  constructor
  · intro x y
    exact (HelperEntropy.join_has hu hv hq (L.1 x y) (hx.mask x y)).budget
      (by omega)
  intro y
  exact (plus hh (HelperEntropy.join_has hu hv hq (L.2 y) (hx.body y))
    (constant (f y))).budget (by omega)

end

section

variable {q p u v h l n d o : ℕ} [NeZero q] [NeZero p] [NeZero u] [NeZero v] [NeZero h] [NeZero l]
variable (e : Fin d ⊕ Fin o ≃ Fin n) (g : GSWGadget.Parameters q) (pub a : ℕ)
local notation "M" => errorCount g n pub
local notation "N" => d.choose 2
local notation "Tri" => BatchTranscript (ZMod p) d (d.choose 2)
local notation "Funs" => BatchTranscript (ZMod q) d (errorCount g n pub) → ProbComp Bool
local notation "W" => UniformInterval.sample q
local notation "Batch" => BatchTranscript (ZMod q) d (errorCount g n pub)
local notation "Q" => ZMod q
local notation "Grid" => BatchTranscript (ZMod u) d (errorCount g n pub)
local notation "Tape" => Recycle.Coins (d.choose 2 - 1) (errorCount g n pub)
local notation "Shifts" => Fin (errorCount g n pub) → ZMod q

def prepare (l v : ℕ) (c : Tape) (L : Grid) (f : Shifts) (X : Tri) : Batch :=
  NativeResize.widen q L (recycle (down v (drop X)) c) f + correction e g pub a l X

variable {i w W' : ℕ}

omit [NeZero v] [NeZero p] in
theorem prepared (hq : q = 2^W') (hp : p = 2^w) (hv : v = 2^i)
    (hl : l = 2^(W'-w)) (hu : u = 2^(W'-i)) (he : q = l*p) (ha : q = u*v)
    (hi : i ≤ w) (hw : w ≤ W') (c : Tape) (L : Grid) (f : Shifts) :
    Builds (batch p d N w)
      (pull (prepare (p := p) e g pub a l v c L f) (batch q d M W')) (gates d M N i W') := by
  have hr := raise_size (n := d) (r := N) hl hp he
  have hs := expand_size (p := p) hu hv hi ha c L f
  rw [Nat.sub_add_cancel hw] at hr
  rw [Nat.sub_add_cancel (hi.trans hw)] at hs
  have hc := core hq e a g pub hr
  apply bundle
  constructor
  · intro x y
    exact (plus hq (hs.mask x y) (negate hq (hc.mask x y))).budget (by unfold per; omega)
  intro y
  exact (plus hq (hs.body y) (hc.body y)).budget (by unfold per; omega)

omit [NeZero p] in
theorem randomized (hq : q = 2^W') (hp : p = 2^w) (hv : v = 2^i)
    (hl : l = 2^(W'-w)) (hu : u = 2^(W'-i)) (he : q = l*p) (ha : q = u*v)
    (hi : i ≤ w) (hw : w ≤ W') (χ : ProbComp Q)
    {F : Funs} {s : ℕ} (hf : Mixture (batch q d M W') F s) :
    Mixture (batch p d N w) (fun X ↦ test u v χ (fun _ ↦ correction e g pub a l X) F (drop X))
      (gates d M N i W' + s) := by
  let tape : ProbComp (Tape × Grid × (Shifts)) := do
    let c ← $ᵗ Tape
    let L ← $ᵗ Grid
    let f ← ProbComp.sampleIID M χ
    return (c,L,f)
  let J := fun (x : Tape × Grid × (Shifts)) ↦ prepare (p := p) e g pub a l v x.1 x.2.1 x.2.2
  have hh : (fun X : Tri ↦ test u v χ (fun _ ↦ correction e g pub a l X) F (drop X)) =
      fun X ↦ tape >>= fun x ↦ F (J x X) := by
    funext X
    simp only [test,liftTest,loadBatch,move,tape,J,prepare,bind_assoc,LawfulMonad.pure_bind]
  rw [hh]
  exact IntervalCover.Circuit.randomized tape J F
    (fun x ↦ prepared e g pub a hq hp hv hl hu he ha hi hw x.1 x.2.1 x.2.2) hf

end

end

/-! ## Error and gate bounds with the original stored distribution -/

section

theorem shorter (r m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    Recycle.cost (r-1) m x ≤ Recycle.cost r m x + Recycle.cost r m x := by
  have hr : (2:ℝ)^r ≤ 4 * 2^(r-1) := by
    have h := pow_le_pow_right₀ (by norm_num : 1 ≤ (2:ℝ))
      (show r ≤ 2+(r-1) by omega)
    rwa [pow_add,show (2:ℝ)^2 = 4 by norm_num] at h
  have h : x / (2:ℝ)^(r-1) ≤ 4*(x / 2^r) := by
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    simpa only [mul_left_comm (4:ℝ) x,← mul_assoc,mul_comm x (4:ℝ)] using
      mul_le_mul_of_nonneg_left hr hx
  have hs := Real.sqrt_le_sqrt h
  rw [Real.sqrt_mul (by norm_num),show Real.sqrt 4 = 2 by
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num : (0:ℝ) < 2)]; norm_num] at hs
  unfold Recycle.cost
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (by linarith only [hs]) (Nat.cast_nonneg _)

theorem error_bound (v u d m R t B a : ℕ) [NeZero v] :
    realCost v u d m R t B a ≤
      NativeTriangle.realCost v u d m R t B a + NativeTriangle.realCost v u d m R t B a := by
  let L := Reduction.loss m R t
  have ht : L (NativeResize.movement d (d.choose 2-1) u B) ≤
      L (NativeResize.movement d (d.choose 2) u B) := by
    unfold L Reduction.loss NativeResize.movement
    gcongr
    exact Nat.sub_le _ _
  have he := shorter (d.choose 2) m (Nat.cast_nonneg (α := ℝ) (Fintype.card (Recycle.Vec v d)))
  have hn (x : ℕ) : 0 ≤ L x := by unfold L Reduction.loss; positivity
  unfold realCost NativeTriangle.realCost
  dsimp only [L] at ht hn
  linarith only [ht,he,hn (2^a),hn (NativeResize.movement d (d.choose 2) u B)]

open IntervalCover (radiusAt noise)
open FreeSet (aux index)
open IntervalTriangle (Table signals)

section
variable (k : ℕ)
local notation "N" => dimension k
local notation "q" => modulus k
local notation "J" => FreeSet.index k
local notation "B" => narrowPrecision (FreeSet.index k)
local notation "g" => native k
local notation "pub" => publicSamples k
local notation "rad" => radiusAt k
local notation "retry" => retries k
local notation "offer" => ViewObserver k
local notation "a" => width k - width (FreeSet.index k) / 3
local notation "l" => 2^(width k - width (FreeSet.index k))
local notation "v" => 2^(width (FreeSet.index k)/3)
local notation "u" => 2^(width k-width (FreeSet.index k)/3)
local notation "realView" => GSWOneCircular.real (native k) (dimension k) (publicSamples k) (noise k)

variable (e : Fin (aux k) ⊕ Fin (dimension k-aux k) ≃ Fin (dimension k))
local notation "W" => width k
local notation "w" => width (FreeSet.index k)
local notation "p" => modulus (FreeSet.index k)
local notation "r" => width (FreeSet.index k)/3
local notation "S" => StoredParity.Circuit.wires k
local notation "µ" => noise k
local notation "ε" => IntervalTriangle.cost k

def compiled (F : offer) : Table k → ProbComp Bool :=
  compile e g pub a l u v rad retry (Restriction.reduce e g pub F)

theorem close (he : B ≤ v) (F : offer) :
    |score (IntervalTriangle.source k) (compiled k e F) - score realView F| ≤ ε + ε := by
  unfold score
  change |Pr[= true | IntervalTriangle.source k >>= compiled k e F].toReal -
    Pr[= true | GSWOneCircular.real g N pub (UniformInterval.sample q rad retry) >>= F].toReal| ≤ _
  rw [← probOutput_congr rfl (Core.block_law e g pub rad retry F)]
  have ht := block e g pub a (IntervalTriangle.small_split k)
    (IntervalTriangle.large_split k) (IntervalTriangle.lift k) (IntervalTriangle.factor k)
    (pow_dvd_pow 2 (IntervalTriangle.widths k).1) rfl rad retry B
    (IntervalTriangle.scales k he) (narrow J) (narrow_support_bound J) (Restriction.reduce e g pub F)
  refine ht.trans ((error_bound _ _ _ _ _ _ _ _).trans ?_)
  exact add_le_add (le_add_of_nonneg_right (by unfold Recycle.cost; positivity))
    (le_add_of_nonneg_right (by unfold Recycle.cost; positivity))

theorem efficient (P : Polynomial ℕ) (F : offer) (hf : Mixture S F (P.eval k)) :
    Mixture (signals k) (compiled k e F) ((NativeTriangle.budget P).eval k) := by
  obtain ⟨hr,hs,hw⟩ := IntervalTriangle.widths k
  obtain ⟨U,hU,z,f,hz,ht,hf',he⟩ := randomized e g pub a
    (show q = 2^W by unfold modulus; rfl) (show p = 2^w by unfold modulus; rfl)
    (show v = 2^r from rfl) rfl rfl (IntervalTriangle.lift k) (IntervalTriangle.large_split k)
    (hr.trans hs) hw µ (IntervalTriangle.exterior k e P F hf)
  exact ⟨U,hU,z,f,hz,ht,fun i ↦ (hf' i).budget (IntervalTriangle.gate_bound k P),he⟩

end

end

end FormalProof4FHE.LWE.GSWOneCircular.OmitChallenge
