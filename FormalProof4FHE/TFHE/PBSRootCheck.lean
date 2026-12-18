module

public import Std

@[expose] public section

/-!
# Integer checker for the interleaved FFT coefficient table

Integer pairs in units of 2^(-107) give the 2048 roots in positive
angle order. The proofs of the seed and the scan are in PBSRoots and
PBSTwiddles. This module is shared by the native checker and the kernel.
-/

namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Words.Fourier.Stockham

/-- The quarter-turn table entry may contain an approximation of zero.
Every other nonzero coordinate is large enough to use the coarser grid. -/
def trigBits (k : Int) : Nat := if k % 1024 = 512 then 107 else 61

namespace Roots

def scale : Int := 2^107

structure Point where
  re : Int
  im : Int

/-- Approximations to the turns 512, 256, ..., 1. -/
def half : Nat → Point
  | 0 => ⟨0,162259276829213363391578010288128⟩
  | 1 => ⟨114734634956362014553563009489834,114734634956362014553563009489834⟩
  | 2 => ⟨149908024822593105400070403100000,62093936990080650101354736031355⟩
  | 3 => ⟨159141510322965421864483827683305,31655214566715335148336521944223⟩
  | 4 => ⟨161477954061309030491322236530233,15904190306742027280401560275275⟩
  | 5 => ⟨162063828424155519477203070276986,7961685352058205205207550961045⟩
  | 6 => ⟨162210407368664980533795621509940,3982041992628211912778136122111⟩
  | 7 => ⟨162247059004086386819656587394316,1991170927822919880308642418102⟩
  | 8 => ⟨162256222344181710488644792597750,995604205879276731323199206845⟩
  | _ => ⟨162258513206158572411908723043318,497804445702153668385922861749⟩

def seed := half 9

def ax (a b : Point) := a.re*b.re - a.im*b.im
def ay (a b : Point) := a.re*b.im + a.im*b.re

def one : Point := ⟨scale,0⟩

def step (a : Point) : Point := ⟨ax a seed / scale, ay a seed / scale⟩

def gridOK (k : Nat) (n : Int) :=
  decide (n % 2^(107-trigBits k) = 0)

def entryOK (k : Nat) (a p : Point) : Bool :=
  gridOK k p.re && gridOK k p.im &&
    decide ((p.re - a.re).natAbs + (p.im - a.im).natAbs ≤ 7*2^53)

def scan (k : Nat) (a : Point) : List Point → Bool
  | [] => true
  | p :: rest => entryOK k a p && scan (k+1) (step a) rest

def checkTable (entries : List Point) : Bool :=
  decide (entries.length = 2048) && scan 0 one entries

end Roots
end FormalProof4FHE.TFHE.PBSCheck.Tail.Words.Fourier.Stockham
