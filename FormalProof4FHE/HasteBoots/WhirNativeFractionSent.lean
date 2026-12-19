module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionPathGroups
public import FormalProof4FHE.HasteBoots.WhirHonestNativeMaskMint

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionSent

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

/-- The selected cursor is the one whose first challenge was sampled by
the same fork. Reuse both observations and continue with the actual nonces. -/
theorem selector (hb : b = u) (hd : d = v) (run : Run w Eta (ff,out) log) :
    answer NoncePlan w = some ns ↔ answer Post w = some ns := by
  subst u v
  rw [original w c a b d h ref] at run
  have ok := WhirHonestEtaSelector.hit A standalone c h a b d m w early (ff,out)
    (congrArg Prod.fst run)
  rw [mine,WhirHonestPostRisk.schedule,WhirHonestPrepare.success]
  exact ⟨fun ⟨y,k,l⟩ => (Option.some.inj (k.symm.trans ok)) ▸ l,fun k => ⟨_,ok,k⟩⟩

theorem filled (hb : b = u) (hd : d = v) (run : Run w Eta (ff,out) log)
    (post : answer Post w = some ns) {p : WhirProofLoop.Proof} {tr : WhirContinuation.Trace}
    (gen : build A w Stage ns = some (p,tr)) :
    Made = some { ff with proof := p } := by
  have got := (selector c ref w h a b d m u v ff out ns hb hd run).mpr post
  subst u v
  rw [original w c a b d h ref] at run
  have fired : answer (throughEta A w c P a b d S m) w = some (ff,out) :=
    congrArg Prod.fst run
  unfold WhirHonestNativeMaskMint.proof
  rw [got,Option.bind_eq_bind,Option.bind_some]
  apply Option.bind_eq_some_iff.mpr
  refine ⟨({ff with proof := p},out,tr),?_,rfl⟩
  unfold generate
  rw [fired,Option.bind_some]
  exact Option.bind_eq_some_iff.mpr ⟨_,gen,rfl⟩

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionSent
