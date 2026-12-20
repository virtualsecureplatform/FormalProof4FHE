module
public import FormalProof4FHE.TFHE.PBSMinorDifference
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Minor
open Double Triple.Dormant Fiber

abbrev Weight := Fin 17
def value (a : Weight) : Z := (a.val:Z) - 8

theorem weights {d : Direction} (hd : capped d) (z w : Cipher) :
    ∃ a : Weight, coeff z d - coeff w d = value a := by
  obtain ⟨p,hp,he⟩ := hd z
  obtain ⟨q,hq,hf⟩ := hd w
  rw [abs_le] at hp hq
  refine ⟨⟨(p-q+8).toNat,by omega⟩,?_⟩
  have hs : ((p-q+8).toNat:ℤ) = p-q+8 := by omega
  rw [he,hf,value]
  simp only
  rw [← Int.cast_natCast,hs,Int.cast_add,Int.cast_sub,Int.cast_ofNat]
  ring

def relation (x y z w : Cipher) (a b : Z) :=
  ∀ v, 2 * (coeff z v - coeff w v) = a*coeff x v + b*coeff y v

theorem equation {x y z w : Cipher} {d e : Direction} (h : nullPair x y d e)
    (hn : ¬difference x y z w) :
    relation x y z w (coeff z d - coeff w d) (coeff z e - coeff w e) := by
  intro v
  apply sub_eq_zero.mp
  exact determine
    (fun u => 2 * (coeff z u - coeff w u) -
      ((coeff z d - coeff w d)*coeff x u + (coeff z e - coeff w e)*coeff y u))
    (by
      intro i j r
      simp only [History.linear]
      ring) (fun u hu => by
        have he := equal_on_null x y z w h hn hu
        rw [project,project] at he
        linear_combination he) v

/-- Exhaustive alternative for two previous and two current signed requests.
There are at most 289 coefficient pairs even when earlier requests overlap. -/
theorem dependent (x y z w : Cipher) (hx : active x) (hy : active y)
    (hn : ¬difference x y z w) :
    ∃ a b, relation x y z w (value a) (value b) := by
  have h : ∃ d e, nullPair x y d e := by
    by_cases hp : multiple x y
    · obtain ⟨d,hd⟩ := parallel x y hx hp
      exact ⟨d,0,hd⟩
    obtain ⟨d,e,he⟩ := split x y hx hy hp
    exact ⟨d,e,elim he⟩
  obtain ⟨d,e,he⟩ := h
  obtain ⟨a,ha⟩ := weights he.1 z w
  obtain ⟨b,hb⟩ := weights he.2.1 z w
  exact ⟨a,b,by rw [←ha,←hb];exact equation he hn⟩
end Circuit.Minor
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
