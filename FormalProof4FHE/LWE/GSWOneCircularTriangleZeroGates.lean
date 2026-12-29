import FormalProof4FHE.LWE.GSWOneCircularTriangleZeroCenter

/-! # Ordinary extension and resampling with polynomial circuits -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.TriangleZero
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open IntervalCover (noise)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FreeSet (aux)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open NativeTriangle (move test)
open Restriction (Masks)
open IntervalCover.Circuit.Gates.Decode (queryPoly query_eval)
open NativeResize (liftTest loadBatch)
open FormalProof4FHE.BlockBinary

/-! ## The mask and response circuitry for the added rows -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "g" => native k
local notation "pub" => publicSamples k
local notation "offer" => ViewObserver k
local notation "E" => IntervalTriangle.split k
local notation "W" => width k
local notation "q" => modulus k
local notation "S" => StoredParity.Circuit.wires k
local notation "mid" => batch (modulus k) (aux k) (count k) (width k)
local notation "big" => HelperEntropy.signals k
local notation "ext" => Masks (modulus k) (dimension k - aux k) (count k)
local notation "outer" => Bits (dimension k - aux k)

theorem extend_size (c : outer) (A : ext) :
    BatchSize mid W (fun X ↦ PartialSearch.extend E X c A) (adder W) := by
  have hq : q = 2^W := by unfold modulus; rfl
  constructor
  · intro i j
    change Has mid W (fun X ↦ Sum.elim X.1 A ((IntervalTriangle.split k).symm i) j) _
    cases (IntervalTriangle.split k).symm i with
    | inl x => exact (input.mask x j).budget (Nat.zero_le _)
    | inr x => exact (constant (A x j)).budget (Nat.zero_le _)
  intro j
  exact (plus hq (input.body j) (constant ((binaryEmbed c ᵥ* A) j))).budget (by omega)

theorem exterior (P : Polynomial ℕ) (D : offer) (hd : Mixture S D (P.eval k)) :
    Mixture mid (project k D) ((queryPoly (queryPoly P)).eval k) := by
  let tape : ProbComp (outer × ext) := do
    let c ← $ᵗ outer
    let A ← $ᵗ ext
    return (c,A)
  let extendWith := fun x : outer × ext ↦ fun X ↦ PartialSearch.extend E X x.1 x.2
  have hx : Mixture big (liftObserver g N pub D) ((queryPoly P).eval k) := by
    rw [show liftObserver g N pub D = NativeResize.query k D 0 by
      funext X
      simp only [NativeResize.query,add_zero,liftObserver]]
    exact NativeResize.query_gate k D P hd 0
  obtain ⟨I,hI,z,f,hz,ht,hf,he⟩ := IntervalCover.Circuit.randomized tape extendWith
    (liftObserver g N pub D) (fun x ↦ bundle (extend_size k x.1 x.2)) hx
  have heq : project k D = fun X ↦ tape >>= fun x ↦ liftObserver g N pub D
      (extendWith x X) := by
    funext X
    simp only [project,extend,tape,extendWith,bind_assoc,LawfulMonad.pure_bind]
  rw [heq]
  exact ⟨I,hI,z,f,hz,ht,fun i ↦ (hf i).budget (by
    rw [query_eval (queryPoly P)]
    exact Nat.le_succ _),he⟩

end

/-! ## Polynomial readout of the ordinary short digits -/

section

variable {p q v u d n m i w W : ℕ} [NeZero q] [NeZero u] [NeZero v]
local notation "Src" => BatchTranscript (ZMod p) d n
local notation "Dst" => BatchTranscript (ZMod q) d m
local notation "Grid" => BatchTranscript (ZMod u) d m
local notation "Tape" => Recycle.Coins n m
local notation "Shifts" => Fin m → ZMod q

theorem recycle (hu : u = 2^(W-i)) (hv : v = 2^i) (hi : i ≤ w) (hw : w ≤ W)
    (hq : q = u*v) (χ : ProbComp (ZMod q)) {F : Dst → ProbComp Bool} {s : ℕ}
    (hf : Mixture (batch q d m W) F s) :
    Mixture (batch p d n w) (test u v χ (fun _ ↦ 0) F)
      (NativeTriangle.gates d m n i W + s) := by
  let tape : ProbComp (Tape × Grid × (Shifts)) := do
    let c ← $ᵗ Tape
    let L ← $ᵗ Grid
    let f ← ProbComp.sampleIID m χ
    return (c,L,f)
  let J := fun (z : Tape × Grid × (Shifts)) (X : Src) ↦
    NativeResize.widen q z.2.1 (Recycle.recycle (NativeTriangle.down v X) z.1) z.2.2
  have hh : (test u v χ (fun _ ↦ 0) F : Src → ProbComp Bool) =
      fun X ↦ tape >>= fun z ↦ F (J z X) := by
    funext X
    simp only [test,liftTest,loadBatch,move,tape,J,add_zero,bind_assoc,LawfulMonad.pure_bind]
  rw [hh]
  refine IntervalCover.Circuit.randomized tape J F (fun z ↦ ?_) hf
  have hs := NativeTriangle.expand_size (p := p) hu hv hi hq z.1 z.2.1 z.2.2
  rw [Nat.sub_add_cancel (hi.trans hw)] at hs
  apply (bundle hs).budget
  unfold NativeTriangle.gates NativeTriangle.per
  exact Nat.mul_le_mul_left _ (by omega)

end

section

variable (k : ℕ)
local notation "offer" => ViewObserver k
local notation "µ" => noise k
local notation "S" => StoredParity.Circuit.wires k

theorem read_size (P : Polynomial ℕ) (F : offer) (hf : Mixture S F (P.eval k)) :
    Mixture (IntervalTriangle.signals k) (read k F) ((NativeTriangle.budget P).eval k) := by
  obtain ⟨hr,hs,hw⟩ := IntervalTriangle.widths k
  apply TableMoment.grow _ (IntervalTriangle.gate_bound k P)
  exact recycle rfl rfl (hr.trans hs) hw (IntervalTriangle.large_split k) µ (exterior k P F hf)

end

end FormalProof4FHE.LWE.GSWOneCircular.TriangleZero
