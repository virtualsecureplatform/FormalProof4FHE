import FormalProof4FHE.LWE.GSWOneCircularNativeTriangleEndpoint

/-! # A polynomial bound for the table observer -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeTriangle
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
open NativeResize (merge liftTest loadBatch ready)

/-! ## Boolean circuits for both uses of the same table -/

section

variable {q u v p h n m r : ℕ} [NeZero q] [NeZero u] [NeZero v] [NeZero p] [NeZero h]
local notation "U" => ZMod u
local notation "V" => ZMod v
local notation "P" => ZMod p
local notation "Body" => Fin m → ZMod q
local notation "C" => Recycle.Coins r m

variable {i j t w : ℕ}

omit [NeZero v] [NeZero p] in
theorem down_has {X : Type} {S : Signals X} {f : X → P}
    (hv : v = 2^i) (hi : i ≤ w) (hf : Has S w f 0) :
    Has S i (fun x ↦ ((f x).val : V)) 0 := by
  refine (hf.series (n := 0) (Builds.wires ?_)).budget (Nat.add_zero _).le
  rintro _ ⟨a,rfl⟩
  refine ⟨⟨a.val,a.isLt.trans_le hi⟩,?_⟩
  funext x
  simp only [word,BitVec.getLsbD_ofNat,ZMod.val_natCast,hv,Nat.testBit_mod_two_pow,
    decide_eq_true a.isLt,decide_eq_true (a.isLt.trans_le hi),Bool.true_and]

omit [NeZero v] [NeZero p] in
theorem down_size (hv : v = 2^i) (hi : i ≤ w) :
    BatchSize (batch p n r w) i (down v) 0 :=
  ⟨fun x y ↦ down_has hv hi (input.mask x y),fun y ↦ down_has hv hi (input.body y)⟩

omit [NeZero p] [NeZero q] in
theorem raise_size {l : ℕ} [NeZero l] (hl : l = 2^j) (hp : p = 2^w) (he : q = l*p) :
    BatchSize (batch p n r w) (j+w) (raiseBatch q l) 0 :=
  ⟨fun x y ↦ HelperEntropy.join_has hl hp he 0 (input.mask x y),
    fun y ↦ HelperEntropy.join_has hl hp he 0 (input.body y)⟩

omit [NeZero q] [NeZero v] [NeZero p] in
theorem expand_size (hu : u = 2^t) (hv : v = 2^i) (hi : i ≤ w) (hq : q = u*v)
    (c : C) (L : BatchTranscript U n m) (f : Body) :
    BatchSize (batch p n r w) (t+i)
      (fun X ↦ NativeResize.widen q L (recycle (down v X) c) f) (r*adder i+adder (t+i)) := by
  have hh : q = 2^(t+i) := by rw [pow_add,← hu,← hv,hq]
  have hx := recycled hv (down_size (p := p) (n := n) hv hi) c
  rw [zero_add] at hx
  constructor
  · intro x y
    exact (HelperEntropy.join_has hu hv hq (L.1 x y) (hx.mask x y)).budget
      (Nat.le_add_right _ _)
  intro y
  exact (plus hh (HelperEntropy.join_has hu hv hq (L.2 y) (hx.body y))
    (constant (f y))).budget (by omega)

end

/-! ## A polynomial circuit for deriving a full internal batch -/

section

variable {q p u v h l n d o : ℕ} [NeZero q] [NeZero p] [NeZero u] [NeZero v] [NeZero h] [NeZero l]
variable (e : Fin d ⊕ Fin o ≃ Fin n) (g : GSWGadget.Parameters q) (pub a : ℕ)
local notation "M" => errorCount g n pub
local notation "N" => d.choose 2
local notation "Q" => ZMod q
local notation "Tri" => BatchTranscript (ZMod p) d (d.choose 2)
local notation "Batch" => BatchTranscript (ZMod q) d (errorCount g n pub)
local notation "Funs" => BatchTranscript (ZMod q) d (errorCount g n pub) → ProbComp Bool
local notation "W" => UniformInterval.sample q

local notation "Grid" => BatchTranscript (ZMod u) d (errorCount g n pub)
local notation "Tape" => Recycle.Coins (d.choose 2) (errorCount g n pub)
local notation "Shifts" => Fin (errorCount g n pub) → ZMod q

def per (z i W' : ℕ) :=
  z*adder i + adder W' + (scaleCost W' + scaleCost W' + scaleCost W') + adder W'

def gates (d m z i W' : ℕ) := (d+1)*m*W'*per z i W'

def prepare (l v : ℕ) (c : Tape) (L : Grid) (f : Shifts) (X : Tri) : Batch :=
  NativeResize.widen q L (recycle (down v X) c) f + correction e g pub a l X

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
    Mixture (batch p d N w) (test u v χ (correction e g pub a l) F) (gates d M N i W' + s) := by
  let tape : ProbComp (Tape × Grid × (Shifts)) := do
    let c ← $ᵗ Tape
    let L ← $ᵗ Grid
    let f ← ProbComp.sampleIID M χ
    return (c,L,f)
  let J := fun (x : Tape × Grid × (Shifts)) ↦ prepare (p := p) e g pub a l v x.1 x.2.1 x.2.2
  have hh : (test u v χ (correction e g pub a l) F : Tri → ProbComp Bool) =
      fun X ↦ tape >>= fun x ↦ F (J x X) := by
    funext X
    simp only [test,liftTest,loadBatch,move,tape,J,prepare,bind_assoc,LawfulMonad.pure_bind]
  rw [hh]
  exact IntervalCover.Circuit.randomized tape J F
    (fun x ↦ prepared e g pub a hq hp hv hl hu he ha hi hw x.1 x.2.1 x.2.2) hf

end

/-! ## All original mask rows and controls from the internal batch -/

section

open Tangent.Clique.Direct.Flip.Original (size size_eq)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
variable (m : DimFamily) (k : ℕ)
local notation "idx" => atRoot k
local notation "N" => dimension k
local notation "M" => count k
local notation "W" => width k
local notation "w" => width (atRoot k)
local notation "q" => modulus k
local notation "a" => cutoff k
local notation "g" => native k
local notation "pub" => publicSamples k
local notation "offer" => ViewObserver k
local notation "ok" => atRoot k ≤ k
local notation "r" => scale k + atRoot k
local notation "v" => 2^(scale k + atRoot k)
local notation "d" => m.len k
local notation "T" => Nat.choose (m.len k) 2
open IntervalCover.Circuit.Gates.Decode (queryPoly query_eval)
open Restriction (extend masks Masks shift known)
local notation "big" => HelperEntropy.signals k
local notation "mid" => batch (modulus k) (m.len k) (count k) (width k)
local notation "small" => batch (modulus (atRoot k)) (m.len k) (Nat.choose (m.len k) 2) (width (atRoot k))
local notation "E" => split m k
local notation "ext" => Masks (modulus k) (dimension k - m.len k) (count k)
local notation "outer" => Bits (dimension k - m.len k)
local notation "S" => StoredParity.Circuit.wires k

theorem extend_size (b : outer) (A : ext) :
    BatchSize mid W (extend E g pub b A) (adder W) := by
  have hq : q = 2^W := by unfold modulus; rfl
  constructor
  · intro i j
    change Has mid W (fun X ↦ Sum.elim X.1 A ((split m k).symm i) j - shift E g pub b i j) _
    simp only [sub_eq_add_neg]
    cases (split m k).symm i with
    | inl x => exact (plus hq (input.mask x j) (constant (-shift E g pub b i j))).budget (by omega)
    | inr x => exact (constant (A x j + -shift E g pub b i j)).budget (Nat.zero_le _)
  intro j
  simp only [extend,Pi.sub_apply,Pi.add_apply,add_sub_assoc]
  exact (plus hq (input.body j) (constant ((binaryEmbed b ᵥ* A) j -
    Layout.cross g N pub (known E b) j))).budget (by omega)

theorem exterior (P : Polynomial ℕ) (D : offer) (hd : Mixture S D (P.eval k)) :
    Mixture mid (Restriction.reduce E g pub D) ((queryPoly (queryPoly P)).eval k) := by
  let tape : ProbComp (outer × ext) := do
    let b ← $ᵗ outer
    let A ← $ᵗ ext
    return (b,A)
  let J := fun x : outer × ext ↦ extend E g pub x.1 x.2
  have hx : Mixture big (liftObserver g N pub D) ((queryPoly P).eval k) := by
    rw [show liftObserver g N pub D = NativeResize.query k D 0 by
      funext X
      simp only [NativeResize.query,add_zero,liftObserver]]
    exact NativeResize.query_gate k D P hd 0
  obtain ⟨I,hI,z,f,hz,ht,hf,he⟩ := IntervalCover.Circuit.randomized tape J
    (liftObserver g N pub D) (fun x ↦ bundle (extend_size m k x.1 x.2)) hx
  have heq : Restriction.reduce E g pub D = fun X ↦ tape >>= fun x ↦ liftObserver g N pub D
      (J x X) := by
    funext X
    simp only [Restriction.reduce,tape,J,bind_assoc,LawfulMonad.pure_bind]
  rw [heq]
  exact ⟨I,hI,z,f,hz,ht,fun i ↦ (hf i).budget (by
    rw [query_eval (queryPoly P)]
    exact Nat.le_succ _),he⟩

noncomputable def budget (P : Polynomial ℕ) :=
  let W₀ := (Polynomial.X+1)^2
  let A := W₀ * (4*W₀+2)
  let L := W₀ * (2*A)
  (size+1)*rowPolynomial*W₀*(size^2*A+A+(L+L+L)+A)+queryPoly (queryPoly P)

theorem gate_bound (hk : ok) (P : Polynomial ℕ) :
    gates d M T r W + (queryPoly (queryPoly P)).eval k ≤ (budget P).eval k := by
  have he : (budget P).eval k =
      gates N M (N^2) W W + (queryPoly (queryPoly P)).eval k := by
    simp only [budget,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
      Polynomial.eval_X,Polynomial.eval_one,Polynomial.eval_ofNat,size_eq,rowPolynomial_eval]
    rfl
  rw [he]
  have hd : d ≤ N := m.upper k
  have ht : T ≤ N^2 := (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left hd _)
  obtain ⟨hr,hs,hw⟩ := bits_fit k hk
  have hh := hr.trans (hs.trans hw)
  unfold gates per adder
  gcongr

theorem efficient (hk : ok) (P : Polynomial ℕ) (D : offer) (hd : Mixture S D (P.eval k)) :
    Mixture small (observer m k D) ((budget P).eval k) := by
  obtain ⟨hr,hs,hw⟩ := bits_fit k hk
  obtain ⟨I,hI,z,f,hz,ht,hf,he⟩ := randomized E g pub a
    (show q = 2^W by unfold modulus; rfl) (show modulus idx = 2^w by unfold modulus; rfl)
    (show v = 2^r from rfl) rfl rfl (modulus_split k hk) (split_large k hk)
    (hr.trans hs) hw (fresh k) (exterior m k P D hd)
  exact ⟨I,hI,z,f,hz,ht,fun i ↦ (hf i).budget (gate_bound m k hk P),he⟩

abbrev signals := small

/-- This sufficient condition quantifies over every polynomial-size table test.
The equivalence in `circular_iff` concerns the specific stored tests. -/
theorem circular_of_all (hl : Hard dimension)
    (hs : ∀ (P : Polynomial ℕ) (F : ∀ i, Table m i → ProbComp Bool),
      (∀ᶠ i in atTop, Mixture (signals m i) (F i) (P.eval i)) →
      negligible (fun i ↦ ENNReal.ofReal (difference m i (F i)))) : Circular := by
  apply (circular_iff m hl).mpr
  intro P D hd
  exact hs (budget P) (fun i ↦ observer m i (D i))
    (smaller.mono fun i hi ↦ efficient m i hi P _ (hd i))

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeTriangle
