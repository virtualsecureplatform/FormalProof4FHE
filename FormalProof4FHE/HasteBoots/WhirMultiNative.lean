module
public import FormalProof4FHE.HasteBoots.WhirMultiRegistration
public import FormalProof4FHE.HasteBoots.WhirMultiCompose

@[expose] public section
/-! Instantiate the work estimates at the registered v13 decoder. -/
namespace FormalProof4FHE.HasteBoots.WhirMultiNative
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open WhirHonestNativePublic (Trusted)
open WhirPbsRows (Ciphertext)
open WhirHonestNativeSources (Bound)
open WhirHonestNativeStagePair (rotation switching)
open WhirHonestNativeSchema (blind switchBank)
open WhirHonestNativeConfig (Context build)
open WhirHonestNativeBlinding (Blinding install)
open WhirHonestNativeRoute (publicDecoder)
open WhirHonestStreamProfile (profile)
open WhirHonestNativeVeil (Tail)
open WhirGoldFour (K)
open WhirOtp (Memory)
open OracleProgram (Program)
open scoped Classical
open WhirMultiRegistration (Public register visible)
open WhirMultiInteraction (Budget Strategy)
open WhirMultiCompose (Verifier failure full Valid Down)
noncomputable section

open WhirHonestNativePairedSetup (mask)
open WhirHonestNativeResult (Roots)
open WhirHonestParentChecked (forged)
open WhirHonestStreamDesign (Request)

variable (t : Trusted) (x y : Ciphertext 728) (a : Fin 18 → Digest) (b : Fin 25 → Digest)
    (c : Context) (mem first second : Memory) (m : ℕ → K) (tail : Tail) (u : Blinding 25)
    (h : Bound t x y a b)

local notation "L" => rotation t x y a b h
local notation "R" => switching t x y a b h
local notation "V" => mask m tail
local notation "F" => install V L
local notation "G" => install u R
local notation "D" => publicDecoder t x y c (blind a) (switchBank b) F G mem first second

local notation "P" => profile (WhirHonestNativeSeed.Recipe.c (build c (blind a) (switchBank b) F G mem first second))

def configured : Verifier := ⟨P,D,le_rfl⟩

def good (p : Public) :=
  Bound (WhirMultiRegistration.install t p) x y p.2.2.1 p.2.2.2

/-- The rejection fallback only defines behavior on the setup failure event. -/
def verifier (p : Public) : Verifier :=
  if ok : good t x y p then
    configured (WhirMultiRegistration.install t p) x y p.2.2.1 p.2.2.2
      c mem first second m tail u ok
  else
    ⟨⟨WhirHonestNativeLookup.br WhirHonestNativeComparisons.br,
      WhirHonestNativeLookup.ks WhirHonestNativeComparisons.ks,c.index,
      2^22,WhirHonestNativeAllocation.gates,11,by infer_instance,c.pow18,c.profile,c.aux⟩,
      fun _ => none,le_rfl⟩

variable (attack : Public → Strategy)

def bad (B : Budget) :=
  failure (register t x y c.lc c.rc) (good t x y)
    (verifier t x y c mem first second m tail u) attack B

theorem adaptive (W : ℕ) (lo : 1 ≤ W) (B : Budget) (down : Down B)
    (valid : W ≤ 2^128 → Valid W B) :
    (law.prod law) (bad t x y c mem first second m tail u attack B) ≤
      (W : ENNReal) / 2^128 := by
  by_cases hi : W ≤ 2^128
  · exact WhirMultiCompose.joint _ _ _ _ (visible t x y c.lc c.rc)
      (WhirHonestNativeRootRisk.bound t x y c.lc c.rc) W lo B down (valid hi)
  refine MeasureTheory.prob_le_one.trans ?_
  rw [ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (by finiteness)),one_mul]
  exact_mod_cast (Nat.lt_of_not_ge hi).le

theorem sender (W : ℕ) (lo : 1 ≤ W) :
    (law.prod law) (bad t x y c mem first second m tail u attack
      (WhirMultiSender.bounded W)) ≤ (W : ENNReal) / 2^128 :=
  adaptive t x y c mem first second m tail u attack W lo _
    (WhirMultiCompose.senderDown W) (WhirMultiCompose.sender W)

theorem total (W : ℕ) (lo : 1 ≤ W) :
    (law.prod law) (bad t x y c mem first second m tail u attack (full W)) ≤
      (W : ENNReal) / 2^128 :=
  adaptive t x y c mem first second m tail u attack W lo _
    (WhirMultiCompose.fullDown W) (fun _ => WhirMultiCompose.total W)

end
end FormalProof4FHE.HasteBoots.WhirMultiNative
