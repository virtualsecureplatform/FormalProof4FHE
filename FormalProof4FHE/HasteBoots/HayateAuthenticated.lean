module
public import FormalProof4FHE.HasteBoots.HayateVerification
public import FormalProof4FHE.HasteBoots.HayateStagePrefix

@[expose] public section
/-!
# Authenticated packets for the two opening stages

Opening verification consumes the submitted indexed values and paths.
The corresponding algebraic packet is built from the snapshots, using
the same shape, sumchecks and replies. It supplies both the list for
BatchFold and the prefix views used by the registered games.
-/
namespace FormalProof4FHE.HasteBoots.HayateAuthenticated

open NativeRootMessage (Digest)
open HayateGoldSix (K)
open HayateProfiles (Tape)
open HayateStagePrefix (Size)
open HayateInitial (Source)
open HayateEta (beta)
open HayateCandidates (Row)
open HayateVerification (Check)
open HayateOpeningScript (Replies data)
open HayateQuantumFold (scalar)
open HayateMultiproof (Opening)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open WhirMultiProof (Cache)
open WhirAgreement (mix)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 22000

structure Main (prof : Protocol16BlowupProfile) (r : ℕ) where
  source : Source true (18+beta prof) r
  blocks : source.Proof
  size : Size
  batch : size.Sparse 18 r
  replies : Replies r
  inner : Digest
  y : K
  tail : HayateSuffix.Main

structure Key (prof : Protocol16BlowupProfile) (g : ℕ) where
  source : Source false (11+beta prof) (26*g+13)
  blocks : source.Proof
  size : Size
  batch : size.Sparse 11 (26*g+13)
  y : K
  tail : HayateSuffix.Key

variable {prof : Protocol16BlowupProfile} {r g : ℕ} (m : Main prof r) (v : Key prof g)
    (small : g ≤ 1024)

def Main.packet : HayateStagePrefix.Main prof r m.size :=
  ⟨m.source.rows,m.batch,m.replies,m.y,m.tail.proof prof m.inner⟩

def Key.packet : HayateStagePrefix.Key prof g v.size :=
  ⟨v.source.rows,v.batch,v.y,v.tail.proof prof v.source.layout.ctx⟩

def Main.stage := m.packet.stage prof
def Key.stage := v.packet.stage prof small

theorem Main.present : ∃ z, (HayateStagePrefix.main prof r).stage z = m.stage :=
  ⟨⟨m.size,m.packet⟩,rfl⟩

theorem Key.present : ∃ z, (HayateStagePrefix.key prof small).stage z = v.stage small :=
  ⟨⟨v.size,v.packet⟩,rfl⟩

theorem Main.overBase : HayateBase.overBase m.stage.code m.stage.ys :=
  m.source.overBase (HayatePcs.params prof)

theorem Key.overBase : HayateBase.overBase (v.stage small).code (v.stage small).ys :=
  v.source.overBase (HayateKey.params prof)

def Main.loss (final : Cache) := m.source.loss final ∨ m.tail.loss prof final
def Key.loss (final : Cache) := v.source.loss final ∨ v.tail.loss prof final

def Main.head := HayateFront.main prof m.y (m.tail.proof prof m.inner)
def Key.head := HayateFront.key prof v.y (v.tail.proof prof v.source.layout.ctx)

def Main.auth (coeff : Fin r → K) :
    Opening (m.head.proof (HayatePcs.params prof) (mix m.source.rows coeff)) :=
  .next _ _ (m.blocks.linear coeff) rfl (m.tail.auth prof m.inner)

def Key.auth (eta : K) :
    Opening (v.head.proof (HayateKey.params prof) (WhirEtaAgreement.batch v.source.rows eta)) :=
  .next _ _ (v.blocks.switching eta) rfl (v.tail.auth prof v.source.layout.ctx)

theorem Main.loss_eq (coeff : Fin r → K) (final : Cache) :
    (m.auth coeff).loss final = m.loss final := rfl

theorem Key.loss_eq (eta : K) (final : Cache) : (v.auth eta).loss final = v.loss final := rfl

def Main.opening (w : Row) (values : Fin r → K) :
    Check (m.stage.opening.program w values) m.loss := by
  refine Check.bind _ ?_
  intro z
  refine Check.bind _ ?_
  intro z'
  refine Check.bind _ ?_
  intro coins
  let c := data w values m.replies z z'
  exact Check.opening (m.auth (scalar ∘ coins.raw))
    (c.combined 18 (scalar ∘ coins.raw) (scalar coins.g) (scalar coins.h))

def Key.opening (w : Row) (values : Fin (26*g+13) → K) :
    Check ((v.stage small).opening.program w values) v.loss := by
  refine Check.bind _ ?_
  intro coin
  exact Check.opening (v.auth (scalar coin)) (HayateKey.combined w values (scalar coin))

def Main.check : Check m.stage.verify m.loss :=
  Check.stage m.stage m.opening

def Key.check : Check (v.stage small).verify v.loss :=
  Check.stage (v.stage small) (v.opening small)

variable (final : Cache) (raw : List Tape)

theorem Main.equivalence (safe : ¬ m.loss final) :
    m.check.verify final raw ↔ m.check.paths final raw ∧ m.stage.verify.run raw :=
  m.check.equivalence _ _ safe

theorem Key.equivalence (safe : ¬ v.loss final) :
    (v.check small).verify final raw ↔ (v.check small).paths final raw ∧
      (v.stage small).verify.run raw :=
  (v.check small).equivalence _ _ safe

end
end FormalProof4FHE.HasteBoots.HayateAuthenticated
