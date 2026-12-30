module
public import FormalProof4FHE.HasteBoots.HayateSwitchMixedStore

@[expose] public section
/-! Services for dot_base_ext6_avx512. A contiguous load checks its
full eight-word window. The MAC needs three distinct arrays and the
same in-bounds index for each. The scalar remainder uses the native
lazy-word multiplication and assignment operations. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

namespace Packed
open NativeFields NativeFieldRepresentation
open HayateGoldSix HayateGoldSix.Simd

open Wire (Sextic value)
open Tile (Rows row rows iter)

namespace Mixed
open Source.Code (Entry Path Total)
open Output (same)

abbrev Scalars := ℕ → U

def scalars (n : ℕ) (f : Scalars) : V := .vector n fun i => single (f i)

def block (f : Scalars) (start : ℕ) : Reg := fun i => f (start+i.val)

def stores (m : Tile.M) (p q r : ℕ) (a : V × V × V) :=
  ((m.write p a.1).write q a.2.1).write r a.2.2

def calls (load : Tile.Ops) (op : Product) (id : ℕ) (xs : List V) (m : Tile.M) : Reply Reg Unit :=
  match id,xs with
  | 291,[.vector n _] => some (.word n,m)
  | 503,[] => some (.custom (dup (word 0)),m)
  | 608,[.vector n get] => some (.iter n get 0,m)
  | 609,[.iter n get 0,.word i] =>
    if i ≤ n then some (.iter n get i,m) else none
  | 610,[.iter n get i] =>
    if i+8 ≤ n then some (.custom (fun k => reg (get (i+k.val)) 0),m)
    else none
  | 512,[.subptr p [i],.subptr q [j],.subptr r [k],.custom a,.custom b,
      .custom e,.custom t,.custom z] =>
    if p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ i = j ∧ i = k ∧
        (same e eps && same t Simd.base && same z (word 1)) then
      (put op (m.slots p) (m.slots q) (m.slots r) i a b).map
        (fun w => (.empty,stores m p q r w))
    else none
  | 623,[f] => (generate f).map (·,m)
  | 206,[.custom x,.custom y] => some (single (load.native.binary .times (x 0) (y 0)),m)
  | _,_ => Tile.shared load id xs m

def engine (load : Tile.Ops) (op : Product) : Machine Reg Unit :=
  ⟨Tile.globals,calls load op⟩

abbrev vm := engine Tile.fast fast
abbrev body := Code.avxBase

theorem engine_eq : engine Tile.actual actual = vm := by
  rw [Tile.actual_eq,actual_eq]

structure Task where
  n : ℕ
  m : ℕ
  a : Rows
  x : Scalars

namespace Task
variable (t : Task)

def limit := min t.n t.m
def groups := t.limit/8
def atIndex (i : ℕ) := term (t.a i) (t.x i)
def upto (j : ℕ) := ∑ i ∈ Finset.range j, t.atIndex i
def args := [rows t.n t.a,scalars t.m t.x]

def common : Live Reg :=
  [(1,rows t.n t.a),(2,scalars t.m t.x),(3,.word t.limit),(8,E),(10,B),(12,I),(13,P),
    (22,.word t.groups)]

def loop (i : ℕ) (s : Limbs) : Entry Reg Unit :=
  ⟨21,(28,iter i t.groups)::(16,low s)::(18,middle s)::(20,high s)::t.common,()⟩

theorem enter : (t.loop 0 zero).has (Code.invoke vm body 11 t.args ()) := by
  obtain ⟨hl,hm,hh⟩ := initial
  exact ⟨rfl,rfl,rfl,hl.symm,hm.symm,hh.symm,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem groups_fit (fit : t.limit < 2^34) : t.groups < 2^31 := by
  unfold groups
  omega

theorem window {i : ℕ} (lt : i < t.groups) : i*8+8 ≤ t.n ∧ i*8+8 ≤ t.m := by
  unfold groups limit at lt
  omega

end Task

end Mixed

end Packed

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
