module
public import FormalProof4FHE.HasteBoots.HayateSwitchBaseFirst

@[expose] public section
/-! The second product starts the odd carry chain. -/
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

def wideStart : Entry Unit Unit :=
  ⟨9,(t.added i d true s).live,()⟩

theorem choose_wide : Path stepVM stepBody (t.added i d true s) 1 (t.wideStart i d s) := by
  exact fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

def pickSecond : Entry Unit Unit :=
  ⟨12,(21,tuple s.2)::(23,.word (i+1))::(t.added i d true s).live,()⟩
def columnSecond : Entry Unit Unit :=
  ⟨14,(27,.word d.val)::(t.pickSecond i d s).live,()⟩
def loadSecond : Entry Unit Unit :=
  ⟨16,(21,tuple s.2)::(22,gold (t.a (i+1) d).val)::(30,.word (i+1))::
    (t.added i d true s).live,()⟩
def second : Entry Unit Unit :=
  ⟨18,(20,tuple (t.first (i+1) d s.2))::(t.added i d true s).live,()⟩

theorem second_run (lt : i+1 < t.len) (fit : t.len < 2^30) :
    Path stepVM stepBody (t.wideStart i d s) 4 (t.second i d s) := by
  obtain ⟨ha,hx⟩ := lt_min_iff.mp lt
  have eq : (i+1) % 2^64 = i+1 := Nat.mod_eq_of_lt (by omega)
  have w : Path stepVM stepBody (t.wideStart i d s) 1 (t.pickSecond i d s) := by
    intro bank
    let m := (t.wideStart i d s).before stepVM stepBody bank 0
    change Entry.has _ (Dot.guard m ((i+1) % 2^64 < t.n) 12)
    rw [eq,Dot.guard_ok m ha]
    exact ⟨rfl,rfl,rfl,congrArg Cell.word eq,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  have j : Path stepVM stepBody (t.pickSecond i d s) 1 (t.columnSecond i d s) := by
    intro bank
    let m := (t.pickSecond i d s).before stepVM stepBody bank 0
    change Entry.has _ (Dot.guard m (d.val < 6) 14)
    rw [Dot.guard_ok m d.isLt]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  have x : Path stepVM stepBody (t.columnSecond i d s) 1 (t.loadSecond i d s) := by
    intro bank
    let m := (t.columnSecond i d s).before stepVM stepBody bank 0
    change Entry.has _ (Dot.guard m ((i+1) % 2^64 < t.m) 16)
    rw [eq,Dot.guard_ok m hx]
    exact ⟨rfl,rfl,rfl,t.read_weight _ d ha,congrArg Cell.word eq,
      rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  have h : Path stepVM stepBody (t.loadSecond i d s) 1 (t.second i d s) := by
    intro bank
    let m := (t.loadSecond i d s).before stepVM stepBody bank 0
    change Entry.has _ (Code.resume 20 18
      ((add [tuple s.2,gold (t.a (i+1) d).val,
        if i+1 < t.m then gold (t.x (i+1)).val else .empty]).map (·,m)))
    rw [ite_eq_left hx,add_run]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  exact ((w.trans j).trans x).trans h

end Task

end BaseDot

end Arithmetic

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
