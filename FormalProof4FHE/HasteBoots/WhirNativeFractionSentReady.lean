module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionSent

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionSentReady

open InputIndexedOracle (World)
open NativeTranscript (Observation)
open WhirHonestLoop (Run)
open WhirGroundQueries (answer)
open WhirLogSelection (Case)
open WhirOtp (Memory)
open WhirGoldFour (K)
open WhirHonestCompleteResponse (config)
open WhirHonestParent (early seed)
open WhirHonestLayout (standalone)
open WhirHonestHeader (finish Header)
open WhirForkVerifier (Wire Output)
open WhirHonestProver (throughEta start generate)
open WhirHonestCompleteMine (mine)
open WhirHonestChain (build Nonces)
open WhirForkPath (Public)
open WhirNativeFractionMixBound (seeded)
open WhirNativeFractionMixAttached (original)
noncomputable section

variable (c : Case) (ref : Public c.n c.m c.k) (w : World) (h : Header)
    (a b d : Memory) (m : ℕ → K) (u v : Memory) (ff : Wire c.k) (out : Output c.k)
    (ns : Nonces) {log : List Observation}
local notation "A" => config c ref
local notation "P" => finish A standalone w c h a b d
local notation "S" => seed A standalone w c a b d
local notation "Stage" => start c P a u v m ff out
local notation "Eta" => throughEta A w c P a u v (seeded c.ctx P S) m
local notation "Post" => WhirHonestPostChain.program A Stage 267
local notation "NoncePlan" => mine A standalone c h a b d m
local notation "Made" => WhirHonestNativeMaskMint.proof c ref standalone h a b d m w

/-- A successful masked sender cannot have taken either early return
before the sumcheck. -/
theorem reached (hb : b = u) (hd : d = v) {wire : Wire c.k} (sent : Made = some wire) :
    answer Eta w ≠ none ∧ ∃ ns, answer NoncePlan w = some ns := by
  subst u v
  unfold WhirHonestNativeMaskMint.proof at sent
  obtain ⟨ns,got,rest⟩ := Option.bind_eq_some_iff.mp sent
  obtain ⟨⟨f,o,tr⟩,done,_⟩ := Option.bind_eq_some_iff.mp rest
  unfold generate at done
  obtain ⟨fo,hs,_⟩ := Option.bind_eq_some_iff.mp done
  rw [original w c a b d h ref]
  exact ⟨by rw [hs]; nofun, ns,got⟩

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionSentReady
