module
public import FormalProof4FHE.HasteBoots.HayateSwitchBaseSecond

@[expose] public section
/-! The third product reuses the updated even chain. -/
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

def pickThird : Entry Unit Unit :=
  ⟨20,(35,tuple (t.first i d s.1))::(37,.word (i+2))::(t.second i d s).live,()⟩
def columnThird : Entry Unit Unit :=
  ⟨22,(41,.word d.val)::(t.pickThird i d s).live,()⟩
def loadThird : Entry Unit Unit :=
  ⟨24,(35,tuple (t.first i d s.1))::(36,gold (t.a (i+2) d).val)::(44,.word (i+2))::
    (t.second i d s).live,()⟩
def third : Entry Unit Unit :=
  ⟨26,(34,tuple (t.first (i+2) d (t.first i d s.1)))::(t.second i d s).live,()⟩

theorem third_run (lt : i+2 < t.len) (fit : t.len < 2^30) :
    Path stepVM stepBody (t.second i d s) 4 (t.third i d s) := by
  obtain ⟨ha,hx⟩ := lt_min_iff.mp lt
  have eq : (i+2) % 2^64 = i+2 := Nat.mod_eq_of_lt (by omega)
  have w : Path stepVM stepBody (t.second i d s) 1 (t.pickThird i d s) := by
    intro bank
    let m := (t.second i d s).before stepVM stepBody bank 0
    change Entry.has _ (Dot.guard m ((i+2) % 2^64 < t.n) 20)
    rw [eq,Dot.guard_ok m ha]
    exact ⟨rfl,rfl,rfl,congrArg Cell.word eq,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  have j : Path stepVM stepBody (t.pickThird i d s) 1 (t.columnThird i d s) := by
    intro bank
    let m := (t.pickThird i d s).before stepVM stepBody bank 0
    change Entry.has _ (Dot.guard m (d.val < 6) 22)
    rw [Dot.guard_ok m d.isLt]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  have x : Path stepVM stepBody (t.columnThird i d s) 1 (t.loadThird i d s) := by
    intro bank
    let m := (t.columnThird i d s).before stepVM stepBody bank 0
    change Entry.has _ (Dot.guard m ((i+2) % 2^64 < t.m) 24)
    rw [eq,Dot.guard_ok m hx]
    exact ⟨rfl,rfl,rfl,t.read_weight _ d ha,congrArg Cell.word eq,
      rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  have h : Path stepVM stepBody (t.loadThird i d s) 1 (t.third i d s) := by
    intro bank
    let m := (t.loadThird i d s).before stepVM stepBody bank 0
    change Entry.has _ (Code.resume 34 26
      ((add [tuple (t.first i d s.1),gold (t.a (i+2) d).val,
        if i+2 < t.m then gold (t.x (i+2)).val else .empty]).map (·,m)))
    rw [ite_eq_left hx,add_run]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  exact ((w.trans j).trans x).trans h

end Task

end BaseDot

end Arithmetic

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
