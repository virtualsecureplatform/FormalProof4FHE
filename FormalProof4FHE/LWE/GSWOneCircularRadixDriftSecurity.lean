import FormalProof4FHE.LWE.GSWOneCircularRadixDriftComparison

/-! # Bit circuits for packing, translating and reading a single row -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.RadixDrift
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction hiding fixed
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

open StoredParity.Circuit.Correction.Worst.Padding
open FormalProof4FHE.BlockBinary

open NativeTriangle (move)

section

variable {p q L d : ℕ} [NeZero p] [NeZero q]
local notation "Q" => ZMod q
local notation "Words" => Fin L → ZMod p
local notation "Tall" => Fin L → ZMod q
local notation "Tr" => BatchTranscript (ZMod p) d L
local notation "Single" => (Fin d → ZMod q) × ZMod q
local notation "Test" => ((Fin d → ZMod q) × ZMod q) → ProbComp Bool

def row (Y : Single) : BatchTranscript Q d 1 := (Matrix.of fun i _ ↦ Y.1 i,fun _ ↦ Y.2)

def inputs (q d W : ℕ) := pull (row (q := q) (d := d)) (batch q d 1 W)

variable {w : ℕ}

omit [NeZero q] in
theorem packing (hp : p = 2^w) (hq : q = p^L) :
    Builds (batch p d L w) (pull (row ∘ pair q) (batch q d 1 (w*L))) 0 := by
  apply Builds.wires
  rintro _ ⟨_,⟨⟨i,c,j⟩,rfl⟩,rfl⟩
  have hj : ∃ (u : Fin L) (v : Fin w), j.val = v.val + w*u.val := by
    have hh : j.val < L*w := lt_of_lt_of_eq j.isLt (mul_comm _ _)
    obtain ⟨⟨u,v⟩,he⟩ := finProdFinEquiv.surjective (⟨j.val,hh⟩ : Fin (L*w))
    exact ⟨u,v,(congrArg Fin.val he).symm⟩
  obtain ⟨u,v,he⟩ := hj
  have hh (x : Words) :
      (Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.word (w*L) (assemble q x)).getLsbD j.val =
        (Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.word w (x u)).getLsbD v.val := by
    rw [he,WordPacking.pick_bit hp le_rfl,assemble,WordPacking.unpack hq.symm.dvd]
  refine ⟨(i,u,v),?_⟩
  funext X
  cases i with
  | none => exact (hh X.2).symm
  | some i => exact (hh (X.1 i)).symm

def split (p L : ℕ) (Y : Single) : BatchTranscript (ZMod p) d L :=
  (read p L Y.1,unpack p L Y.2)

omit [NeZero q] [NeZero p] in
theorem unpacking (hp : p = 2^w) :
    Builds (inputs q d (w*L)) (pull (split p L) (batch p d L w)) 0 := by
  apply Builds.wires
  rintro _ ⟨_,⟨⟨i,c,j⟩,rfl⟩,rfl⟩
  refine ⟨_,⟨(i,0,⟨j.val + w*c.val,WordPacking.position le_rfl c j⟩),rfl⟩,?_⟩
  funext X
  cases i with
  | none => exact WordPacking.pick_bit hp le_rfl X.2 c j
  | some i => exact WordPacking.pick_bit hp le_rfl (X.1 i) c j

def move (q : ℕ) (u : ZMod q) (X : Tr) : (Fin d → ZMod q) × ZMod q :=
  (vector q X.1,assemble q X.2 + u)

def cost (d W : ℕ) := (d+1)*1*W*(0+0+adder W)

omit [NeZero q] in
theorem translate (hp : p = 2^w) (hq : q = p^L) (u : Q) :
    Builds (batch p d L w) (pull (move q u) (inputs q d (w*L))) (cost d (w*L)) := by
  let f := row ∘ (pair (p := p) (L := L) (d := d) q)
  let U := batch q d 1 (w*L)
  let g : BatchTranscript Q d 1 → BatchTranscript Q d 1 := fun X ↦
    (X.1,fun j ↦ X.2 j + u)
  have he : pull (move (p := p) (L := L) (d := d) q u) (inputs q d (w*L)) =
      pull f (pull g U) := by
    unfold inputs U pull
    rw [Set.image_image,Set.image_image]
    rfl
  have hpow : q = 2^(w*L) := by rw [hq,hp,pow_mul]
  have hg : BatchSize U (w*L) g (0+0+adder (w*L)) :=
    ⟨fun i j ↦ (input.mask i j).budget (Nat.zero_le _),
      fun j ↦ plus hpow (input.body j) (constant u)⟩
  rw [he]
  exact ((packing hp hq).series ((bundle hg).subst f)).budget (Nat.zero_add _).le

theorem simulate_size (hp : p = 2^w) (hq : q = p^L) (r t : ℕ) (F : Test)
    {a : ℕ} (hf : Mixture (inputs q d (w*L)) F a) :
    Mixture (batch p d L w) (simulate r t F) (cost d (w*L) + a) := by
  let G := fun m : Tall ↦ F ∘ move (p := p) (L := L) q (collect p (offset q L r + m))
  exact OrderRank.choose_size (coins q L r t) G
    fun _ ↦ NativeCoupled.compose _ (translate hp hq _) hf

end

end FormalProof4FHE.LWE.GSWOneCircular.RadixDrift
