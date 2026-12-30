module
public import FormalProof4FHE.HasteBoots.HayateSwitchBaseThird

@[expose] public section
/-! The fourth product reuses the updated odd chain. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

namespace Arithmetic
open NativeFields NativeFieldRepresentation NativeGoldArithmetic
open HayateGoldSix (K)
open HayateGoldSix.Lazy
open Wire (Sextic value sextic value_sextic)

namespace BaseDot
open Source.Code (Entry Path Total)

namespace Task
variable (t : Task) (i : ℕ) (d : Fin 6) (s : Chains)

def pickFourth : Entry Unit Unit :=
  ⟨28,(49,tuple (t.first (i+1) d s.2))::(51,.word (i+3))::(t.third i d s).live,()⟩
def columnFourth : Entry Unit Unit :=
  ⟨30,(55,.word d.val)::(t.pickFourth i d s).live,()⟩
def loadFourth : Entry Unit Unit :=
  ⟨32,(49,tuple (t.first (i+1) d s.2))::(50,gold (t.a (i+3) d).val)::(58,.word (i+3))::
    (t.third i d s).live,()⟩
def fourth : Entry Unit Unit :=
  ⟨34,(48,tuple (t.first (i+3) d (t.first (i+1) d s.2)))::(t.third i d s).live,()⟩

theorem fourth_run (lt : i+3 < t.len) (fit : t.len < 2^30) :
    Path stepVM stepBody (t.third i d s) 4 (t.fourth i d s) := by
  obtain ⟨ha,hx⟩ := lt_min_iff.mp lt
  have eq : (i+3) % 2^64 = i+3 := Nat.mod_eq_of_lt (by omega)
  have w : Path stepVM stepBody (t.third i d s) 1 (t.pickFourth i d s) := by
    intro bank
    let m := (t.third i d s).before stepVM stepBody bank 0
    change Entry.has _ (Dot.guard m ((i+3) % 2^64 < t.n) 28)
    rw [eq,Dot.guard_ok m ha]
    exact ⟨rfl,rfl,rfl,congrArg Cell.word eq,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  have j : Path stepVM stepBody (t.pickFourth i d s) 1 (t.columnFourth i d s) := by
    intro bank
    let m := (t.pickFourth i d s).before stepVM stepBody bank 0
    change Entry.has _ (Dot.guard m (d.val < 6) 30)
    rw [Dot.guard_ok m d.isLt]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  have x : Path stepVM stepBody (t.columnFourth i d s) 1 (t.loadFourth i d s) := by
    intro bank
    let m := (t.columnFourth i d s).before stepVM stepBody bank 0
    change Entry.has _ (Dot.guard m ((i+3) % 2^64 < t.m) 32)
    rw [eq,Dot.guard_ok m hx]
    exact ⟨rfl,rfl,rfl,t.read_weight _ d ha,congrArg Cell.word eq,
      rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  have h : Path stepVM stepBody (t.loadFourth i d s) 1 (t.fourth i d s) := by
    intro bank
    let m := (t.loadFourth i d s).before stepVM stepBody bank 0
    change Entry.has _ (Code.resume 48 34
      ((add [tuple (t.first (i+1) d s.2),gold (t.a (i+3) d).val,
        if i+3 < t.m then gold (t.x (i+3)).val else .empty]).map (·,m)))
    rw [ite_eq_left hx,add_run]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  exact ((w.trans j).trans x).trans h

end Task

end BaseDot

end Arithmetic

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
