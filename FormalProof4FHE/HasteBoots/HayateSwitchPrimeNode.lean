module
public import FormalProof4FHE.HasteBoots.HayateSwitchPrimePositions
public import FormalProof4FHE.HasteBoots.HayateSwitchPrimeStage
public import FormalProof4FHE.HasteBoots.HayateSwitchPrimeTailSetup

@[expose] public section
/-! Each recursive subtransform shares the full twiddle table
and a single aligned backing allocation. Derive the stage invariant
from the integer model, including all read and write addresses. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

variable {X : Type}

namespace Prime
open NativeFields (goldilocksModulus)
open NativeFieldRepresentation (GoldWord)
open NativeGoldSolinas (Word)
open Source.Code (Entry Path Total)

structure Node where
  log : ℕ
  depth : ℕ
  half : ℕ
  base : ℕ
  tw : List Word

namespace Node
open NativeGoldNtt (stage breadth depthFirst)

variable (s : Node) (r : ℕ) (x : Row)

def n := 2^s.log
def cap := 2^(s.log+s.depth)
def count := 2^(s.log-(r+1))
def index := s.count r*2^s.depth+s.half*s.count r
def data := window s.base s.n x
def write := patch s.base s.n x
def layer := stage s.log r (s.index r) s.tw (s.data x)
def pass : Pass :=
  ⟨s.cap,s.base,s.n,s.tw.length,s.index r,2^r,s.count r,wordAt s.tw,x,s.write x (s.layer r x)⟩

structure Valid : Prop where
  min : 5 ≤ s.log
  max : s.log+s.depth ≤ 19
  range : s.half < 2^s.depth
  aligned : s.base % 8 = 0
  fits : s.base+s.n ≤ s.cap
  len : s.tw.length = s.cap

theorem multiple {a b : ℕ} (h : a ≤ b) : 2^b%(2^a) = 0 := by
  rw [show 2^b = 2^a * 2^(b-a) by rw [← pow_add,Nat.add_sub_of_le h]]
  exact Nat.mul_mod_right _ _

theorem full (h : s.Valid) : s.cap % 8 = 0 :=
  multiple (a := 3) (b := s.log+s.depth) (by have := h.min; omega)

theorem groups8 (h : s.Valid) : s.n % 8 = 0 :=
  multiple (a := 3) (b := s.log) (by have := h.min; omega)

theorem cap_lt (h : s.Valid) : s.cap < 2^64 :=
  Nat.pow_lt_pow_right (by decide) (by have := h.max; omega)

theorem small (h : s.Valid) : s.n < 2^64 := by
  have := h.fits
  have := s.cap_lt h
  omega

theorem positive : 0 < s.count r := by unfold count; positivity

theorem size (lt : r < s.log) : 2*2^r*s.count r = s.n := by
  rw [n,count,← pow_succ',← pow_add,Nat.add_sub_of_le lt]

theorem end_le (h : s.Valid) (lt : r < s.log) :
    s.index r+s.count r ≤ s.cap := by
  have z := Nat.mul_le_mul_right (s.count r) h.range
  rw [Nat.succ_mul,Nat.mul_comm (2^s.depth)] at z
  have e : s.count r*2^s.depth*2 = 2^(s.log-(r+1)+s.depth+1) := by
    rw [pow_succ,pow_add,count]
  have bound : 2^(s.log-(r+1)+s.depth+1) ≤ s.cap :=
    Nat.pow_le_pow_right (by decide) (by omega)
  unfold index
  omega

theorem index_lt (h : s.Valid) (lt : r < s.log) : s.index r < 2^64 :=
  lt_of_le_of_lt (le_trans (by exact Nat.le_add_right _ _) (s.end_le r h lt)) (s.cap_lt h)

theorem equations (lt : r < s.log) (j : ℕ) (hj : j < s.count r) (k : ℕ) (hk : k < 2^r) :
    (s.pass r x).pairAt ((s.pass r x).pos j) k ((s.pass r x).factor j) := by
  have e := Nat.mul_le_mul_left (2*2^r) (Nat.succ_le_of_lt hj)
  rw [Nat.mul_succ,s.size r lt] at e
  have lo : 2*2^r*j+k < s.n := by omega
  have hi : 2*2^r*j+2^r+k < s.n := by omega
  have p := Schedule.stage_pairs s.log r (s.index r) j k s.tw (s.data x) hk hi
  unfold data at p
  dsimp only at p
  rw [window_read lo,window_read hi] at p
  dsimp only [Pass.pairAt,Pass.factor,Pass.pos,pass,write,layer]
  rw [Nat.add_assoc s.base (2*2^r*j) k,Nat.add_assoc s.base (2*2^r*j) (2^r),
    Nat.add_assoc s.base (2*2^r*j+2^r) k,patch_inside lo,patch_inside hi]
  exact p

theorem valid (h : s.Valid) (lt : r < s.log) : (s.pass r x).Valid := by
  refine ⟨s.full h,h.aligned,h.fits,s.cap_lt h,by change 0 < 2^r; positivity,
    s.positive r,s.size r lt,?_,patch_outside _ _ _ _,s.equations r x lt⟩
  change s.index r+s.count r ≤ s.tw.length
  rw [h.len]
  exact s.end_le r h lt

end Node

end Prime
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
