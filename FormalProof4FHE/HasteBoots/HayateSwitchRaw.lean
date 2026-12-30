module
public import FormalProof4FHE.HasteBoots.HayateSwitchPacket
public import FormalProof4FHE.HasteBoots.HayateQuantumFold

@[expose] public section
/-! Raw query indices and sextic field vectors. One answer is a prefix of a
uniform byte stream. Exhausting that prefix is included in the attack event.
The index law applies before sorting and deduplication. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch
open Finset Module HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

namespace PublicCoin

open HayateTape HayateFiatShamir WhirNoPowQueries HayateGoldSix
open NativeAtomicIndexLaw NativeIndexRequest

set_option maxRecDepth 12000
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 1024

variable {f t b : ℕ} {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]


omit [Nonempty X] in
theorem fraction_eq (event : X → Prop) [inst : DecidablePred event] :
    fraction event = ((univ.filter event).card : ℝ) / Fintype.card X := by
  rw [Subsingleton.elim inst (fun _ => Classical.propDecidable _)]
  rfl

def Sampler.of_law (get : Y → Option X)
    (law : ∀ event, fraction (fun y => (get y).elim True event) ≤
      1 / (2:ℝ)^320 + fraction event) : Sampler Y X where
  read := get
  lift event inst small := by
    have normal : fraction event ≤ 3 / (2:ℝ)^268 := by
      rw [@fraction_eq X _ event inst,div_le_div_iff₀ (by positivity) (by positivity)]
      exact_mod_cast small
    have h := (law event).trans ((add_le_add_right normal _).trans
      (by norm_num : 1 / (2:ℝ)^320 + 3 / (2:ℝ)^268 ≤ 1 / (2:ℝ)^266))
    rw [fraction_eq,div_le_div_iff₀ (by positivity) (by positivity),one_mul] at h
    exact_mod_cast h

local instance : SampleableType K := SampleableType.ofFintype _

def fields (t : ℕ) (raw : RawNoPow f) : Option (Fin t → K) :=
  (HayateTape.read (t*6) raw).map (CanonicalExtensionSampler.assemble basis)

theorem field_law (e : (Fin t → K) ≃ X) (event : X → Prop) :
    fraction (fun y : RawNoPow f => ((fields t y).map e).elim False event) =
      (BudgetedUniformSequence.completion step f (t*6)).toReal * fraction event := by
  let : SampleableType X := SampleableType.ofFintype _
  simp only [fields,Option.elim_map]
  rw [prime_law]
  apply congrArg (_ * ·)
  have law := (CanonicalExtensionSampler.uniform_assembly basis t (fun v => event (e v))).trans
    (SampleableType.prEvent_uniformSample_equiv e event)
  exact (real_uniform _).symm.trans ((congrArg ENNReal.toReal law).trans (real_uniform _))

def fieldSampler (room : 32 * (t*6) + 320 ≤ 31 * f) (e : (Fin t → K) ≃ X) :
    Sampler (RawNoPow f) X :=
  Sampler.of_law (fun y => (fields t y).map e) fun event =>
    (suspended _ (field_law e) event).trans (add_le_add_left (excess_le room) _)

theorem index_law (fits : b ≤ 64) (event : (Fin t → Fin (2^b)) → Prop) :
    fraction (fun y : RawNoPow t => event (typedDraws b t y)) = fraction event := by
  let e := (splitBlock b t fits).trans (Equiv.prodComm _ _)
  have same (y : RawNoPow t) : typedDraws b t y = (e y).1 := (splitBlock_snd b t fits y).symm
  have law := (SampleableType.prEvent_uniformSample_equiv e (fun v => event v.1)).trans
    (SampleableType.prEvent_uniformSample_fst event)
  simp_rw [same]
  exact (real_uniform _).symm.trans ((congrArg ENNReal.toReal law).trans (real_uniform _))

def indexSampler (room : t ≤ f) (fits : b ≤ 64) :
    Sampler (RawNoPow f) (Fin t → Fin (2^b)) :=
  Sampler.of_law (fun y => some (typedDraws b t (HayateQuantumFold.firstBytes room y))) (by
    intro event
    simp only [Option.elim_some]
    rw [HayateQuantumFold.prefix_law room (fun y => event (typedDraws b t y)),index_law fits]
    exact le_add_of_nonneg_left (by positivity))

end PublicCoin

end
end FormalProof4FHE.HasteBoots.HayateSwitch
