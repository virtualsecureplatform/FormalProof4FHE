module
public import FormalProof4FHE.HasteBoots.HayateSwitchBaseAll
public import FormalProof4FHE.HasteBoots.HayateSwitchOpenOrder

@[expose] public section
/-! Connect Rust's two slice lengths to the list semantics of column
openings. The representation of each raw base word is preserved and
only the common prefix contributes to the result. -/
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

def compute (w : List K) (x : List GoldWord) :=
  (Task.mk w.length x.length (fun i => sextic (w[i]?.getD 0))
    (fun i => x[i]?.getD 0)).extension

theorem compute_eq (w : List K) (x : List GoldWord) :
    compute w x = some (((w.zip x).map Columns.baseTerm).sum) := by
  rw [compute,Task.raw_dot,← Fin.sum_univ_eq_sum_range,← List.sum_ofFn]
  congr 2
  apply List.ext_getElem
  · simp
  intro i h _
  rw [List.length_ofFn] at h
  obtain ⟨hw,hx⟩ := lt_min_iff.mp h
  rw [List.getElem_ofFn,List.getElem_map,List.getElem_zip]
  simp only [List.getElem?_eq_getElem hw,List.getElem?_eq_getElem hx,
    Option.getD_some,value_sextic]
  rfl

end BaseDot

end Arithmetic

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
