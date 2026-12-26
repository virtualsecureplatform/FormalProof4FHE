import FormalProof4FHE.LWE.GSWOneCircularPairSampleEndpoint

/-! # Polynomial circuits for the three-word comparison -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.PairGates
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

open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open TFHE.NoiseBounds
open Mini.Remix (atRoot smaller square_bound poly_mono index_negligible)
open NativeResize (loadBatch)
open DigitOffset (trial assemble weighted)
open NativeTriangle (down down_size move split_large)
open DigitMix (top mask)
open PairSample (observer test correction room)

/-! ## Taking the middle bits of a shifted word -/

section

variable {q p z v u n m : ℕ} [NeZero q] [NeZero p] [NeZero z] [NeZero v] [NeZero u]
variable {i j t w W' : ℕ}
local notation "P" => ZMod p

omit [NeZero v] [NeZero p] [NeZero z] in
theorem top_has {X : Type} {S : Signals X} {f : X → P} {a : ℕ}
    (hz : z = 2^j) (hv : v = 2^i) (hw : w = j+i) (hf : Has S w f a) :
    Has S i (fun x ↦ top z v (f x)) a := by
  refine (hf.series (n := 0) (Builds.wires ?_)).budget (Nat.add_zero _).le
  rintro _ ⟨b,rfl⟩
  have hb : b.val + j < w := by omega
  refine ⟨⟨b.val+j,hb⟩,?_⟩
  funext x
  simp only [word,top,BitVec.getLsbD_ofNat,ZMod.val_natCast,hv,hz,Nat.testBit_mod_two_pow,
    Nat.testBit_div_two_pow,decide_eq_true b.isLt,decide_eq_true hb,Bool.true_and]

def digitCost (w i : ℕ) := scaleCost w + adder w + adder i

omit [NeZero v] [NeZero z] in
theorem digit_has {X : Type} {S : Signals X} {f : X → P}
    (hp : p = 2^w) (hz : z = 2^j) (hv : v = 2^i) (hw : w = j+i)
    (O : P) (c : ℕ) (hf : Has S w f 0) :
    Has S i (fun x ↦ top z v (O + c • f x) - top z v O) (digitCost w i) := by
  have hh := top_has hz hv hw (plus hp (constant O) (times hp hf (c : P)))
  simp only [sub_eq_add_neg,nsmul_eq_mul]
  exact (plus hv hh (constant (-top z v O))).budget (by unfold digitCost scaleCost; omega)

end

/-! ## Widening the offset differences to native words -/

section

variable {q p z v u n m : ℕ} [NeZero q] [NeZero p] [NeZero z] [NeZero v] [NeZero u]
variable {i j t w W' : ℕ}
local notation "U" => ZMod u
local notation "Off" => Recycle.Col p n
local notation "Tape" => DigitMix.Tape z 1 m
local notation "Body" => Fin m → ZMod q

omit [NeZero z] [NeZero q] in
theorem assemble_size (hp : p = 2^w) (hz : z = 2^j) (hv : v = 2^i)
    (hw : w = j+i) (hi : w ≤ W') (O : Off) (c : Tape) :
    BatchSize (batch q n 1 W') i
      (fun X ↦ assemble v O (down p X) c) (digitCost w i) := by
  have hd := down_size (p := q) (n := n) (r := 1) hp hi
  constructor
  · intro x y
    change Has _ _ (fun X ↦ top z v (O.1 x + (weighted (Recycle.rows.symm
      (down p X).1) (c y)) x) - top z v (O.1 x)) _
    simpa only [weighted,Fin.sum_univ_one,Pi.smul_apply] using!
      digit_has hp hz hv hw (O.1 x) (c y 0).val (hd.mask x 0)
  intro y
  simpa only [assemble,Recycle.batch,DigitOffset.expand,weighted,Fin.sum_univ_one] using!
    digit_has hp hz hv hw O.2 (c y 0).val (hd.body 0)

omit [NeZero z] [NeZero q] in
theorem widen_size (hp : p = 2^w) (hz : z = 2^j) (hv : v = 2^i) (hw : w = j+i)
    (hi : w ≤ W') (hu : u = 2^t) (hq : q = u*v)
    (O : Off) (c : Tape) (L : BatchTranscript U n m) (f : Body) :
    BatchSize (batch q n 1 W') (t+i)
      (fun X ↦ NativeResize.widen q L (assemble v O (down p X) c) f)
      (digitCost w i+adder (t+i)) := by
  have hh : q = 2^(t+i) := by rw [pow_add,← hu,← hv,hq]
  have hx := assemble_size (q := q) hp hz hv hw hi O c
  constructor
  · intro x y
    exact (HelperEntropy.join_has hu hv hq (L.1 x y) (hx.mask x y)).budget
      (Nat.le_add_right _ _)
  intro y
  exact (plus hh (HelperEntropy.join_has hu hv hq (L.2 y) (hx.body y))
    (constant (f y))).budget (by omega)

end

/-! ## Cost of converting the single equation to a full internal batch -/

section

variable {q p z u v n o : ℕ} [NeZero q] [NeZero p] [NeZero z] [NeZero u] [NeZero v]
variable (e : Fin 2 ⊕ Fin o ≃ Fin n) (g : GSWGadget.Parameters q) (pub a : ℕ)
local notation "M" => errorCount g n pub
local notation "Q" => ZMod q
local notation "Tri" => BatchTranscript (ZMod q) 2 1
local notation "Batch" => BatchTranscript (ZMod q) 2 (errorCount g n pub)
local notation "Funs" => BatchTranscript (ZMod q) 2 (errorCount g n pub) → ProbComp Bool
local notation "Grid" => BatchTranscript (ZMod u) 2 (errorCount g n pub)
local notation "Off" => Recycle.Col p 2
local notation "Tape" => DigitMix.Tape z 1 (errorCount g n pub)
local notation "Shifts" => Fin (errorCount g n pub) → ZMod q

def per (w i W' : ℕ) :=
  digitCost w i + adder W' + (scaleCost W' + scaleCost W' + scaleCost W') + adder W'

def gates (m w i W' : ℕ) := 3*m*W'*per w i W'

def prepare (v : ℕ) [NeZero v] (O : Off) (c : Tape) (L : Grid) (f : Shifts) (X : Tri) : Batch :=
  NativeResize.widen q L (assemble v O (down p X) c) f + correction e g pub a X

variable {i j w W' : ℕ}

omit [NeZero z] in
theorem prepared (hq : q = 2^W') (hp : p = 2^w) (hz : z = 2^j) (hv : v = 2^i)
    (hu : u = 2^(W'-i)) (ha : q = u*v) (hw : w = j+i) (hi : w ≤ W')
    (O : Off) (c : Tape) (L : Grid) (f : Shifts) :
    Builds (batch q 2 1 W') (pull (prepare e g pub a v O c L f) (batch q 2 M W'))
      (gates M w i W') := by
  have hs := widen_size hp hz hv hw hi hu ha O c L f
  rw [Nat.sub_add_cancel (show i ≤ W' by omega)] at hs
  have hc := core hq e a g pub input
  apply bundle
  constructor
  · intro x y
    exact (plus hq (hs.mask x y) (negate hq (hc.mask x y))).budget (by unfold per; omega)
  intro y
  exact (plus hq (hs.body y) (hc.body y)).budget (by unfold per; omega)

theorem randomized (hq : q = 2^W') (hp : p = 2^w) (hz : z = 2^j) (hv : v = 2^i)
    (hu : u = 2^(W'-i)) (ha : q = u*v) (hw : w = j+i) (hi : w ≤ W') (χ : ProbComp Q)
    {F : Funs} {s : ℕ} (hf : Mixture (batch q 2 M W') F s) :
    Mixture (batch q 2 1 W') (test u p z v χ (correction e g pub a) F) (gates M w i W' + s) := by
  let tape : ProbComp (Off × Tape × Grid × (Shifts)) := do
    let O ← $ᵗ Off
    let c ← $ᵗ Tape
    let L ← $ᵗ Grid
    let f ← ProbComp.sampleIID M χ
    return (O,c,L,f)
  let J := fun (x : Off × Tape × Grid × (Shifts)) ↦
    prepare e g pub a v x.1 x.2.1 x.2.2.1 x.2.2.2
  have hh : (test u p z v χ (correction e g pub a) F : Tri → ProbComp Bool) =
      fun X ↦ tape >>= fun x ↦ F (J x X) := by
    funext X
    simp only [test,trial,loadBatch,move,tape,J,prepare,bind_assoc,LawfulMonad.pure_bind]
  rw [hh]
  exact IntervalCover.Circuit.randomized tape J F
    (fun x ↦ prepared e g pub a hq hp hz hv hu ha hw hi x.1 x.2.1 x.2.2.1 x.2.2.2) hf

end

/-! ## A polynomial circuit bound on the three-word observer -/

section

open Tangent.Clique.Direct.Flip.Original (size size_eq)
variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "κ" => scale k
local notation "W" => width k
local notation "q" => modulus k
local notation "a" => cutoff k
local notation "ok" => atRoot k ≤ k
local notation "r" => scale k + atRoot k
local notation "v" => 2^(scale k + atRoot k)
local notation "z" => 2^(8*scale k)
local notation "w" => 8*scale k + (scale k + atRoot k)
local notation "p" => 2^(8*scale k + (scale k + atRoot k))

local notation "g" => native k
local notation "pub" => publicSamples k
local notation "offer" => ViewObserver k
open IntervalCover.Circuit.Gates.Decode (queryPoly query_eval)
open Restriction (extend masks Masks shift known)
local notation "big" => HelperEntropy.signals k
local notation "mid" => batch (modulus k) 2 (count k) (width k)
local notation "small" => batch (modulus k) 2 1 (width k)
local notation "E" => PairSample.split k
local notation "ext" => Masks (modulus k) (dimension k - 2) (count k)
local notation "outer" => Bits (dimension k - 2)
local notation "S" => StoredParity.Circuit.wires k

theorem extend_size (b : outer) (A : ext) :
    BatchSize mid W (extend E g pub b A) (adder W) := by
  have hq : q = 2^W := by unfold modulus; rfl
  constructor
  · intro i j
    change Has mid W (fun X ↦ Sum.elim X.1 A ((PairSample.split k).symm i) j - shift E g pub b i j) _
    simp only [sub_eq_add_neg]
    cases (PairSample.split k).symm i with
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
  obtain ⟨I,hI,seed0,f,hz,ht,hf,he⟩ := IntervalCover.Circuit.randomized tape J
    (liftObserver g N pub D) (fun x ↦ bundle (extend_size k x.1 x.2)) hx
  have heq : Restriction.reduce E g pub D = fun X ↦ tape >>= fun x ↦ liftObserver g N pub D
      (J x X) := by
    funext X
    simp only [Restriction.reduce,tape,J,bind_assoc,LawfulMonad.pure_bind]
  rw [heq]
  exact ⟨I,hI,seed0,f,hz,ht,fun i ↦ (hf i).budget (by
    rw [query_eval (queryPoly P)]
    exact Nat.le_succ _),he⟩

noncomputable def budget (P : Polynomial ℕ) :=
  let W₀ := (Polynomial.X+1)^2
  let A := W₀ * (4*W₀+2)
  let L := W₀ * (2*A)
  3*rowPolynomial*W₀*(L+A+A+A+(L+L+L)+A)+queryPoly (queryPoly P)

theorem gate_bound (hk : ok) (hn : 11 ≤ k) (P : Polynomial ℕ) :
    gates M w r W + (queryPoly (queryPoly P)).eval k ≤ (budget P).eval k := by
  have he : (budget P).eval k =
      gates M W W W + (queryPoly (queryPoly P)).eval k := by
    simp only [budget,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
      Polynomial.eval_X,Polynomial.eval_one,Polynomial.eval_ofNat,rowPolynomial_eval]
    rfl
  rw [he]
  have hx := (room k hk hn).2
  have hy : r ≤ W := by omega
  unfold gates per digitCost scaleCost adder
  gcongr

abbrev signals := small

/-- The stored observer is preceded by a polynomial-size randomized circuit. -/
theorem efficient (hk : ok) (hn : 11 ≤ k) (P : Polynomial ℕ) (D : offer)
    (hd : Mixture S D (P.eval k)) :
    Mixture (signals k) (observer k D) ((budget P).eval k) := by
  obtain ⟨I,hI,x,f,hx,ht,hf,he⟩ := randomized E g pub a
    (show q = 2^W by unfold modulus; rfl) (show p = 2^w from rfl)
    (show z = 2^(8*κ) from rfl) (show v = 2^r from rfl) rfl
    (split_large k hk) rfl (room k hk hn).2 (fresh k) (exterior k P D hd)
  exact ⟨I,hI,x,f,hx,ht,fun i ↦ (hf i).budget (gate_bound k hk hn P),he⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.PairGates
