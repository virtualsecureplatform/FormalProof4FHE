module
public import FormalProof4FHE.HasteBoots.HayateSwitchPackedStore
public import FormalProof4FHE.HasteBoots.HayateSwitchCodeVectorMac

@[expose] public section
/-! Cutpoints for the unrolled Ext6Acc192x8::mac. Each call follows
five bounds checks and a block preparing the arguments. The external
buffer is borrowed at the first slot beyond the 799 body locals. -/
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

namespace Diagonals
open Source.Code (Path Entry)

abbrev body := Code.avxAccumulate
def vm : Machine Reg Unit := ⟨Code.sexticGlobal,calls⟩

structure Job where
  a : Columns
  b : Columns

namespace Job
variable (t : Job)

def frame (n : ℕ) (s : Buffer) : Entry Reg Unit :=
  ⟨12*n,[(799,pack s),(1,.ptr 799),(2,array t.a),(3,array t.b),(4,E),(5,B),(6,I)],()⟩

def Site (n f k : ℕ) (i j : Fin 6) : Prop :=
  ∀ (s : Buffer) (b : Bank Reg),
    let fr := t.frame n s
    let m := fr.before vm body b 5
    vm.run body (fr.start b) 6 = Code.resume (7+22*n) (12*(n+1))
      ((applyMac (pack s) f k (t.a i) (t.b j) E B I).map (fun w => (.empty,m.write 799 w))) ∧
    ∀ y, (t.frame (n+1) y).has (Code.resume (7+22*n) (12*(n+1))
      (some (.empty,m.write 799 (pack y))))

def Step (n : ℕ) (op : Buffer → Buffer) : Prop :=
  ∀ s, Path vm body (t.frame n s) 6 (t.frame (n+1) (op s))

theorem direct {n : ℕ} {k i j : Fin 6} (ok : t.Site n 0 k.val i j) :
    t.Step n (fun s => low s k (t.a i) (t.b j)) := by
  intro s b
  rw [(ok s b).1,applyU]
  exact (ok s b).2 _

theorem wrapped {n : ℕ} {k : Fin 5} {i j : Fin 6} (ok : t.Site n 3 k.val i j) :
    t.Step n (fun s => high s k (t.a i) (t.b j)) := by
  intro s b
  rw [(ok s b).1,applyW]
  exact (ok s b).2 _

attribute [local irreducible] applyMac

theorem row0 :
    t.Site 0 0 0 0 0 ∧
    t.Site 1 3 0 1 5 ∧
    t.Site 2 3 0 2 4 ∧
    t.Site 3 3 0 3 3 ∧
    t.Site 4 3 0 4 2 ∧
    t.Site 5 3 0 5 1 := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals exact fun _ _ => ⟨rfl,fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩⟩

theorem row1 :
    t.Site 6 0 1 0 1 ∧
    t.Site 7 0 1 1 0 ∧
    t.Site 8 3 1 2 5 ∧
    t.Site 9 3 1 3 4 ∧
    t.Site 10 3 1 4 3 ∧
    t.Site 11 3 1 5 2 := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals exact fun _ _ => ⟨rfl,fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩⟩

theorem row2 :
    t.Site 12 0 2 0 2 ∧
    t.Site 13 0 2 1 1 ∧
    t.Site 14 0 2 2 0 ∧
    t.Site 15 3 2 3 5 ∧
    t.Site 16 3 2 4 4 ∧
    t.Site 17 3 2 5 3 := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals exact fun _ _ => ⟨rfl,fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩⟩

theorem row3 :
    t.Site 18 0 3 0 3 ∧
    t.Site 19 0 3 1 2 ∧
    t.Site 20 0 3 2 1 ∧
    t.Site 21 0 3 3 0 ∧
    t.Site 22 3 3 4 5 ∧
    t.Site 23 3 3 5 4 := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals exact fun _ _ => ⟨rfl,fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩⟩

theorem row4 :
    t.Site 24 0 4 0 4 ∧
    t.Site 25 0 4 1 3 ∧
    t.Site 26 0 4 2 2 ∧
    t.Site 27 0 4 3 1 ∧
    t.Site 28 0 4 4 0 ∧
    t.Site 29 3 4 5 5 := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals exact fun _ _ => ⟨rfl,fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩⟩

theorem row5 :
    t.Site 30 0 5 0 5 ∧
    t.Site 31 0 5 1 4 ∧
    t.Site 32 0 5 2 3 ∧
    t.Site 33 0 5 3 2 ∧
    t.Site 34 0 5 4 1 ∧
    t.Site 35 0 5 5 0 := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals exact fun _ _ => ⟨rfl,fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩⟩

end Job
end Diagonals

end Packed

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
