import FormalProof4FHE.LWE.GSWOneCircularRelativeMaskSecurity
import FormalProof4FHE.LWE.GSWOneCircularNativeLiftSecurity

/-! # Short binary projections for each fixed secret -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.BinaryAux
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)

open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open NativeBias (iid_average uniform_average)
open NativeShort (price project mat)
open HelperEntropy (exchange)
open Amplify (swapE pure_flag)
open NativeExtend (medium)
open NativeSpread (fixed uniform start risk branch output simulate shifted embed SmallCost)
open NativeResize (widen merge discrepancy)
open TFHE.NoiseBounds
open HelperEntropy (padding modulus_split high)
open Mini.Remix (atRoot smaller square_bound poly_mono index_negligible)
open Tangent.Clique.Direct.Flip.Original (size size_eq)

open NativeLift (atLow work inspect)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open NativeHints (translated)

/-! ## A binary projection comparison for each fixed secret -/

section

variable {q u n d m v : ℕ} [NeZero q] [NeZero u] [NeZero v]
local notation "V" => ZMod v
local notation "words" => Bits n
local notation "noise" f:arg => ProbComp.sampleIID m f
local notation "Low" => BatchTranscript (ZMod u) n m
local notation "Read" => BatchTranscript (ZMod q) n m → Bool
local notation "mag" => LatticeCrypto.centeredRepr
local notation "W" t:arg l:arg => UniformInterval.sample q t l
local notation "Loss" t:arg l:arg a:arg => Reduction.loss m t l a

noncomputable def projected (u d : ℕ) [NeZero u] (η : ProbComp V) (χ : ProbComp (ZMod q))
    (F : Read) (s : words) :=
  𝔼 L : BatchTranscript (ZMod u) n m, expectation (noise χ) fun f ↦
    NativeSpread.usingKey d η (inspect F L f) s

theorem compare {w l a : ℕ} (hu : u = 2^l) (hv : v = 2^w) (hq : q = u*v) {F : Read}
    (hf : Builds (batch q n m (l+w)) {F} a) (d t r B : ℕ)
    (η : ProbComp V) (hη : ∀ x ∈ support η, (mag x).natAbs ≤ B)
    {δ : ℝ} (hd : SmallCost v d m w (work n d m w (l+w) a) η δ) (s : words) :
    |NativeSpread.fixed (W t r) F (binaryEmbed s) - projected u d η (W t r) F s| ≤
      Loss t r (u+n*u) + (n * δ + Loss t r (u * (B+n*B))) := by
  refine (abs_sub_le _ (𝔼 L : Low, atLow v F L (W t r) (some s)) _).trans ?_
  rw [abs_sub_comm (NativeSpread.fixed _ _ _)]
  apply add_le_add (NativeLift.real_low hq F s t r)
  refine uniform_average _ _ fun L ↦ ?_
  refine (abs_sub_le _ (expectation (noise (W t r)) fun f ↦
    NativeSpread.moved d η (inspect F L f) (some s)) _).trans ?_
  refine add_le_add ?_ (NativeSpread.smooth _ (inspect F L) d η s
    (NativeLift.stability hq F L d t r B η hη))
  exact iid_average _ _ _ fun f _ ↦ NativeSpread.move_bound η (inspect F L f) (some s)
    (fun z j x ↦ hd _ (NativeLift.simulate_gates hu hv hq hf L f (some s) z j x))

end

/-! ## One auxiliary observation per vector of overlap counts -/

section

theorem overlap_le {n : ℕ} (s c : Bits n) : NativeShort.overlap s c ≤ n := by
  calc
    _ ≤ ∑ _ : Fin n, 1 := Finset.sum_le_sum fun i _ ↦ by
      cases s i <;> cases c i <;> decide
    _ = _ := by simp

def code {n d : ℕ} (C : Fin d → Bits n) (s : Bits n) : Fin d → Fin (n+1) :=
  fun j ↦ ⟨NativeShort.overlap s (C j),Nat.lt_succ_of_le (overlap_le _ _)⟩

theorem project_code {n d v : ℕ} (C : Fin d → Bits n) (s : Bits n) :
    (project s C : Fin d → ZMod v) = fun j ↦ ((code C s j).val : ZMod v) := by
  funext j
  exact NativeShort.project_formula s C j

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "J" => atRoot k
local notation "U" => padding k
local notation "V" => modulus (atRoot k)
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "O" => StoredParity.Circuit.View k
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "Low" => BatchTranscript (ZMod (padding k)) (dimension k) (count k)

abbrev Image (d : ℕ) := Fin d → Fin (N+1)

theorem image_card (d : ℕ) : Fintype.card (Image k d) = (N+1)^d := by
  simp only [Image,Fintype.card_fun,Fintype.card_fin]

def draw (d : ℕ) : ProbComp (Ks → Obs) := do
  let L ← $ᵗ Low
  let f ← ProbComp.sampleIID M (fresh k)
  let E ← ProbComp.sampleIID N (ProbComp.sampleIID M (medium J))
  let C ← $ᵗ (Fin d → Bits N)
  let H ← $ᵗ Matrix (Fin d) (Fin M) (ZMod V)
  let e ← ProbComp.sampleIID M (medium J)
  return fun s ↦ widen (modulus k) L (NativeSpread.matrix C E H,project s C ᵥ* H + e) f

def Short (d : ℕ) (X : Ks → Obs) := ∃ (a : Ks → Image k d) (b : Image k d → Obs),
  ∀ s, X s = b (a s)

theorem draw_short (d : ℕ) (X : Ks → Obs) (hx : X ∈ support (draw k d)) : Short k d X := by
  simp only [draw,support_bind,Set.mem_iUnion,support_pure,Set.mem_singleton_iff] at hx
  obtain ⟨L,_,f,_,E,_,C,_,H,_,e,_,rfl⟩ := hx
  refine ⟨code C,fun a ↦ widen (modulus k) L
    (NativeSpread.matrix C E H,(fun j ↦ ((a j).val : ZMod V)) ᵥ* H + e) f,fun s ↦ ?_⟩
  simp only [project_code]

def compressedView (d : ℕ) (s : Ks) (z : Obs) : ProbComp O :=
  (fun X ↦ save (X s + z)) <$> draw k d

theorem read (d : ℕ) (s : Ks) (z : Obs) (g : O → Bool) :
    score (compressedView k d s z) (fun x ↦ pure (g x)) =
      projected U d (medium J) (fresh k) (NativeHints.read k g z) s := by
  simp only [score,compressedView,map_eq_bind_pure_comp,Function.comp_def,
    bind_assoc,PartialSearch.event,Amplify.pure_flag,expectation_pure,
    draw,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card,projected,NativeSpread.usingKey,
    NativeSpread.actual,NativeSpread.fixed]
  rfl

end

end

end FormalProof4FHE.LWE.GSWOneCircular.BinaryAux
