module
public import FormalProof4FHE.HasteBoots.WhirHonestAdaptiveDelta

@[expose] public section
/-! The GKR readers need one seed of the right dimensions. The path proof
reconstructs the realized chain, which may differ from that seed. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestAdaptiveBooks
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open WhirLookupRegistration (Setup)
open WhirOodBinding (Config)
open WhirRepresentative (step)
open WhirLiftFreeze (Source cost)
open WhirGkrBooks (readers risk)
open LiftWhirAndGkr (bjListSize)
noncomputable section

variable {br ks : Setup} {n m k g gl gr rl rr h t b f : ℕ}
    (pr ctx : Digest) (q : ℕ) (prog : OracleProgram.Program (Option (WhirForkVerifier.Result k)))
    (index : ℕ) (cfg : Config 15 2 13 106 g) (seed : WhirGkrCircuit.Plan br ks n m k)
    (left : Source br gl rl h t b f) (right : Source ks gr rr h t b f)

def Protected (w : World) :=
  WhirHonestAdaptiveDelta.Protected pr ctx q prog br ks index cfg w ∧
  WhirGkrBooks.Frozen (step k) prog q pr ctx index w ∧
  WhirGkrTrials.Protected (step k) prog pr q
    (readers pr seed.left left.list (step k) prog q ctx index cfg) w ∧
  WhirGkrTrials.Protected (step k) prog pr q
    (readers pr seed.right right.list (step k) prog q ctx index cfg) w ∧
  WhirLiftFreeze.Frozen (step k) prog q pr left.groups index b f w ∧
  WhirLiftFreeze.Frozen (step k) prog q pr right.groups index b f w

def price (q gl gr b f : ℕ) :=
  (q : ENNReal) * (1 / 2^174) + risk q (bjListSize b f) (bjListSize b f) +
    (cost q gl b + cost q gr b)

theorem protect (hq : q ≤ 2^128) :
    ∃ exc : Set World, law exc ≤ price q gl gr b f ∧
      ∀ w ∉ exc, Protected pr ctx q prog index cfg seed left right w := by
  obtain ⟨d,sd,hd⟩ := WhirHonestAdaptiveDelta.protect pr ctx q prog br ks index cfg
  have size := sd.trans (WhirTopCircuit.numeric (WhirGkrCircuit.design seed) hq)
  obtain ⟨a,sa,ha⟩ := WhirGkrBooks.freeze (step k) prog q pr ctx index
  obtain ⟨y,sy,hy⟩ := WhirGkrTrials.protect (step k) prog pr q
    (readers pr seed.left left.list (step k) prog q ctx index cfg)
  obtain ⟨z,sz,hz⟩ := WhirGkrTrials.protect (step k) prog pr q
    (readers pr seed.right right.list (step k) prog q ctx index cfg)
  obtain ⟨l,sl,hl⟩ := WhirLiftFreeze.freeze (step k) prog q pr left.groups index b f
  obtain ⟨r,sr,hr⟩ := WhirLiftFreeze.freeze (step k) prog q pr right.groups index b f
  have gkr : law (a ∪ (y ∪ z)) ≤ risk q (bjListSize b f) (bjListSize b f) :=
    (measure_union_le _ _).trans (add_le_add (sa.trans le_self_add)
      ((measure_union_le _ _).trans (add_le_add sy sz)))
  refine ⟨(d ∪ (a ∪ (y ∪ z))) ∪ (l ∪ r),(measure_union_le _ _).trans
    (add_le_add ((measure_union_le _ _).trans (add_le_add size gkr))
      ((measure_union_le _ _).trans (add_le_add sl sr))),?_⟩
  intro w out
  simp only [Set.mem_union,not_or] at out
  obtain ⟨⟨nd,na,ny,nz⟩,nl,nr⟩ := out
  exact ⟨hd w nd,ha w na,hy w ny,hz w nz,hl w nl,hr w nr⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestAdaptiveBooks
