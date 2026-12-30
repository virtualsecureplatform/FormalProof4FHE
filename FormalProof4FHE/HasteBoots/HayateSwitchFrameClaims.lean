module
public import FormalProof4FHE.HasteBoots.HayateSwitchFrameObserve

@[expose] public section
/-! Recover both slices of the transmitted claim vector. The leading
values match the out-of-domain points. The trailing values match the
strictly increasing column indices, including after duplicate draws. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

open HayateDesign NativeFields
open HayateGoldSix (K)
open HayateAffineFold HayateOrbit
open PublicCoin Wire Wire.Replay
open NativeRootMessage (Digest)
open Finset

namespace Model
variable {a : Setup} {j k : Fin 6} {d n : ℕ}
variable {p : Plan K} (v : View p) (y : p.Col → K) (ids : p.Draws)

theorem requested_order :
    requested (p := p) ids y = List.ofFn (fun l => y ((picks ids).orderIsoOfFin rfl l).val) := by
  unfold requested
  refine List.ext_getElem (by simp) ?_
  intro l _ lt
  simp only [List.length_ofFn] at lt
  rw [List.getElem_map,List.getElem_ofFn]
  exact congrArg y ((picks ids).orderEmbOfFin_apply rfl ⟨l,lt⟩).symm

theorem leading (l : Fin p.t) :
    (claimValues (v.sparse y) ids)[l.val]? = some (collapse v.rows v.answers l) := by
  rw [claimValues,List.getElem?_append_left (by simp)]
  simp [View.sparse]

theorem suffix :
    (claimValues (v.sparse y) ids).drop p.t =
      List.ofFn (fun l => y ((picks ids).orderIsoOfFin rfl l).val) := by
  rw [← requested_order,claimValues]
  change (List.ofFn _ ++ requested (p := p) ids y).drop p.t = _
  rw [List.drop_append_of_le_length (by simp)]
  simp

def weighted {p : Plan K} (ids : p.Draws) (β : p.Coeff ids) (value : K) (xs : List K) : K :=
  let order := (picks ids).orderIsoOfFin rfl
  β none * value +
    ((∑ l, β (some (.inl l)) * Rust.takeN p.t 0 xs l) +
    ∑ l, β (some (.inr (order l))) * Rust.takeN (picks ids).card 0 (xs.drop p.t) l)

theorem weighted_eq (β : p.Coeff ids) :
    weighted (p := p) ids β v.value (claimValues (v.sparse y) ids) = v.batch y ids β := by
  have pre : Rust.takeN p.t 0 (claimValues (v.sparse y) ids) = collapse v.rows v.answers := by
    funext l
    rw [Rust.takeN,leading]
    rfl
  rw [weighted,pre,suffix,take_ofFn]
  rfl

theorem bundle_count (v : View (P a j)) (y : (P a j).Col → K) (ids : (P a j).Draws) :
    (bundle v y ids).count = (P a j).t := by
  simp only [Bundle.count,bundle,points,vector,ofList,List.length_ofFn,claimValues_length]
  omega

theorem bundle_values (v : View (P a j)) (y : (P a j).Col → K) (ids : (P a j).Draws)
    (l : Fin (P a j).t) :
    (bundle v y ids).values.get l = scalar (collapse v.rows v.answers l) :=
  ofList_get _ _ (leading v y ids l)

end Model

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
