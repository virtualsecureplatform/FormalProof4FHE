module
public import FormalProof4FHE.TFHE.PBSTripleMove
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected
open scoped BigOperators Fin.CommRing
noncomputable section

namespace Triple

/-- A fixed right ciphertext, or the very same wire on both inputs. -/
structure Child where
  suffix : Suffix → Word
  bit : Bool
  noise : Word
  other : Option Cipher

variable (s : Setup stock) (c : Child) (p : Prefix)

def left := encrypt s (rightMask (p,c.suffix)) c.bit c.noise
def right := c.other.getD (left s c p)
def input := Native.combine .nand (left s c p) (right s c p)

def shift (v : Vector) : Equiv.Perm Prefix :=
  Equiv.piCongrRight fun i => addWord (-(if c.other.isSome then 65536 else 32768) * (v i).val)

theorem rear_fixed (q : Prefix) (i : Suffix) :
    input s c q (some (rear i)) = input s c p (some (rear i)) := by
  unfold input right left
  cases c.other <;> simp only [Option.getD,Native.combine,encrypt_rear,rightMask]

theorem phase_fixed (q : Prefix) :
    Native.phase s (input s c q) ≡ Native.phase s (input s c p) [ZMOD 2^32] := by
  have he : Native.phase s (left s c q) ≡ Native.phase s (left s c p) [ZMOD 2^32] :=
    (encrypt_phase _ _ _ _).trans (encrypt_phase _ _ _ _).symm
  have hr : Native.phase s (right s c q) ≡ Native.phase s (right s c p) [ZMOD 2^32] := by
    unfold right
    cases c.other
    · exact he
    · simp only [Option.getD_some]; exact Int.ModEq.refl _
  exact (phase_combined _ _ _ _).trans
    (((he.mul_left _).add (hr.mul_left _)).add_right _ |>.trans (phase_combined _ _ _ _).symm)

theorem shifted (v : Vector) : Shift s (input s c p) (input s c (shift c v p)) v := by
  refine ⟨rear_fixed s c p _,phase_fixed s c p _,?_⟩
  intro i
  let k := some (front admissible i)
  let q := shift c v p
  have hl : ((left s c q k).toNat:ℤ) ≡ (left s c p k).toNat +
      -(if c.other.isSome then 65536 else 32768) * ((v i).val:ℤ) [ZMOD 2^32] := by
    unfold k left
    erw [encrypt_front,encrypt_front,Native.unsigned,Native.unsigned]
    exact (Int.ModEq.trans (Int.emod_emod _ _) (addWord_mod _ _)).trans
      ((Int.ModEq.add_right _ (Int.emod_emod _ _)).symm)
  have hq := combine_eq .nand (left s c q) (right s c q) k
  have hp := combine_eq .nand (left s c p) (right s c p) k
  change ((Native.combine .nand (left s c q) (right s c q) k).toNat:ℤ) ≡
    (Native.combine .nand (left s c p) (right s c p) k).toNat + _ [ZMOD _]
  refine hq.trans (Int.ModEq.trans ?_ (hp.add_right _).symm)
  unfold right
  cases ho : c.other <;> rw [ho] at hl <;>
    norm_num [Gate.form,Int.ModEq] at hl ⊢ <;> omega

def adjust (d : Direction) (u : Vector) :=
  shift c (fun i => -(coeff (input s c 0) d * u i))

variable (t : Twiddles) (r : RowWords)
def out (W : SwitchMasks) := nand s W t r (left s c p) (right s c p)

theorem invariant (W : SwitchMasks) (d : Direction) (u : Vector) :
    out s c (adjust s c d u p) t r (W + move d u) = out s c p t r W := by
  let q := adjust s c d u p
  have he : addr s (keyErrors r) (input s c q) (W + move d u) =
      addr s (keyErrors r) (input s c p) W := by
    apply (shifted s c p _).cancel
    simp only [coeff,rear_fixed s c p 0]
  have hv : switchedWords (loaded s (input s c q) (W + move d u)) (Native.phase s (input s c q)) (keyErrors r) =
      switchedWords (loaded s (input s c p) W) (Native.phase s (input s c p)) (keyErrors r) := by
    funext k
    apply BitVec.eq_of_toNat_eq
    apply Int.ofNat_injective
    exact (switched_eq (loaded s (input s c q) (W + move d u)) _ _ admissible rfl (by decide +kernel) k).trans
      ((congrArg (fun a => addressWords a k) he).trans
        (switched_eq (loaded s (input s c p) W) _ _ admissible rfl (by decide +kernel) k).symm)
  rw [out,out,nand_eq,nand_eq]
  dsimp only [Native.accumulator]
  unfold input at hv
  unfold q at hv
  rw [hv]
  have mk (ct : Cipher) (V : SwitchMasks) (i : RoundIdx) :
      Native.makeKey (t.library stock) (loaded s ct V) (keyErrors r) i =
      Native.makeKey (t.library stock) s (keyErrors r) i := rfl
  simp only [mk]
  rfl
end Triple
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct
