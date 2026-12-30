module
public import FormalProof4FHE.HasteBoots.HayateSwitchWords

@[expose] public section
/-! Retention along the complete verifier route. Each folded scalar consumes
two chain frames and each nonterminal transition consumes six more. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch
open Finset Module HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

namespace Wire
open InputIndexedOracle (Input Byte)
open NativeRootMessage (Digest payload)
open NativeTranscript (utf8)
open TranscriptFrame (littleEndian sized)
open WhirMultiProof (Raw Cache raw raw_inj raw_len array array_len array_inj)

open PublicCoin

set_option maxRecDepth 12000
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 1024

open WhirMultiProof (Adds Collision Safe)
open WhirCacheAgreement (Extends)
open HayateDatabase (Probe)
open HayateFollow (Decoder)

variable {m n : ℕ} {old final : Cache}
variable {Y S X : Type} [Fintype Y] [Fintype X] [Nonempty X]
    {b : Registry} {s : Finset Digest} {role : Bool} {prev : S → List Frame} {l : ℕ}
open HayateGoldSix HayateDesign NativeFields

namespace Retained

variable {d : ℕ} {p : Plan K}
theorem sums (coin : Sampler Y K) (v : K) (k : (Fin d → K) → K → Script Y)
    (c c' : ∀ γ w, Codec S (k γ w))
    (ih : ∀ γ w prev, Retained b s role prev (c γ w) (c' γ w) n) :
    Retained b s role prev (roundCode coin d v k c) (roundCode coin d v k c') (2*d + n) := by
  induction d generalizing prev v with
  | zero => simpa only [Nat.mul_zero,zero_add] using! ih Fin.elim0 v prev
  | succ d step =>
    rw [show 2*(d+1)+n = 1+(1+(2*d+n)) by omega,roundCode,roundCode]
    refine send (Preserved.copy _ (fun _ _ => le_rfl)) fun poly => ?_
    refine draw _ _ le_rfl fun z => ?_
    exact step _ _ _ _ (fun _ _ => ih _ _)

theorem rows (c₀ : Sampler Y (Fin d → K)) (h : d ≤ 3) (k : (Fin d → K) → Script Y)
    (c c' : ∀ γ, Codec S (k γ))
    (ih : ∀ γ prev, Retained b s role prev (c γ) (c' γ) n) :
    Retained b s role prev (firstRows d c₀ h k c) (firstRows d c₀ h k c') (1+n) := by
  cases d with
  | zero => exact before _ rfl le_rfl (ih _ _)
  | succ d => exact draw _ (nonempty_rows d h) le_rfl (fun _ => ih _ _)

theorem transport {x y : Script Y} (eq : x = y) {c c' : Codec S y}
    (h : Retained b s role prev c c' n) :
    Retained (p := x) b s role prev ((congrArg (Codec S) eq).mpr c)
      ((congrArg (Codec S) eq).mpr c') n := by
  subst y
  exact h

theorem failure (fail : Prop) {q : Script Y} {c c' : Codec S q}
    (h : Retained b s role prev c c' n) :
    Retained b s role prev (onFailure fail c) (onFailure fail c') n := by
  unfold onFailure
  split
  · rename_i yes
    exact transport (ite_eq_left yes) h
  · rename_i no
    exact transport (ite_eq_right no) (finish _)


def span : {p : Plan K} → Route p → ℕ
  | _,.last _ => 2
  | _,@Route.step _ _ _ q _ tail => 6 + (2*q.d + span tail)

def FitsAll : {p : Plan K} → Route p → Prop
  | p,.last _ => Registry.Fits p
  | p,.step _ tail => Registry.Fits p ∧ FitsAll tail

theorem fits {r : Route p} (h : FitsAll r) : Registry.Fits p := by
  cases r with
  | last => exact h
  | step => exact h.1

theorem route (coin : Sampler Y K) {r : Route p} (all : FitsAll r) (c : Channels Y r)
    (u : p.State) (i : ℕ) (prev : Metadata → List Frame) :
    Retained b s role prev (routeCode b coin r c u i) (routeCode (b.cut s) coin r c u i)
      (span r) := by
  induction r generalizing prev i with
  | last p =>
    rw [routeCode,routeCode,span]
    refine send (l := 1) (n := 1) (Preserved.copy _ (fun _ _ => le_rfl)) fun a => ?_
    exact draw _ _ (l := 1) (n := 0) le_rfl fun ids => finish _
  | @step p q l tail ih =>
    obtain ⟨_,fit⟩ := all
    rw [routeCode,routeCode,span,show 6+(2*q.d+span tail) =
        1+(1+(1+(1+(2+(2*q.d+span tail))))) by omega]
    refine send (Registry.child_preserved (fits fit) _) fun y => ?_
    refine draw _ _ le_rfl fun z => ?_
    refine send (Preserved.copy _ (fun _ _ => le_rfl)) fun r => ?_
    refine draw _ _ le_rfl fun ids => ?_
    refine draw _ _ le_rfl fun β => ?_
    exact sums _ _ _ _ _ fun _ _ _ => ih fit _ _ _ _

end Retained

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch
