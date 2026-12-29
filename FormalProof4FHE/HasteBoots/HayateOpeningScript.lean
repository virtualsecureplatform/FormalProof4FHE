module
public import FormalProof4FHE.HasteBoots.HayateFront
public import FormalProof4FHE.HasteBoots.HayateRowScript

@[expose] public section
/-!
# Replay of the plain and lifted openings

An opening receives the weight vector and row claims computed by
its caller. It returns the proposition tested by the verifier. The
recovery proof uses only the recorded prefix checks and acceptance.
-/
namespace FormalProof4FHE.HasteBoots.HayateOpeningScript

open HayateProfiles (Tape)
open HayateGoldSix (K)
open HayateQuantumFold (scalar)
open HayateBundles HayateChecks HayateScript HayateFront
open HayateCandidates (Row)
open HayateFold (Params)
open HayateWhirScript (bill)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open LiftWhirAndGkr (round7AgreementUpper)
open WhirAgreement (mix)
open WhirBooleanRows (weight)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 20000

variable {n d r g b : ℕ} {agr : ℚ} {bs : List Bool}

structure Opening (a : Code n d) (ys : Matrix n r) (bs : List Bool) where
  program : Row → (Fin r → K) → Script Prop bs
  recover : ∀ {log : Log} {ok : Prop} (w : Row) (values : Fin r → K),
    Safe log → Runs log (program w values) ok → ok →
      ∃ u ∈ a.list ys, ∀ j, weight d w (u j) = values j

def plainBill (bs : List Bool) := true :: bill 0 bs

def plain (prof : Protocol16BlowupProfile) (small : g ≤ 1024)
    (ys : Matrix (HayateKey.size prof) (26*g+13))
    (tail : Head 11 (round7AgreementUpper (HayateEta.beta prof)) bs) :
    Opening (HayateKey.code prof) ys (plainBill bs) where
  program w values := (Script.wide (HayateKey.test prof ys w values small)).bind fun raw =>
    tail.program (HayateKey.params prof) (WhirEtaAgreement.batch ys (scalar raw))
      (HayateKey.combined w values (scalar raw))
  recover := by
    intro log ok w values safe run accept
    obtain ⟨raw,seen,more⟩ := Runs.bind run
    exact HayateKey.recover prof ys w values small safe
      ⟨Runs.wide seen,tail.recorded _ _ more accept⟩

def liftedBill (r : ℕ) (bs : List Bool) :=
  false :: false :: (HayateRowScript.bill r ++ bill 0 bs)

structure Replies (r : ℕ) where
  first : Fin r → K
  second : Fin r → K

def data (w : Row) (values : Fin r → K) (y : Replies r) (z z' : Tape) :
    HayateLifted.Data r := ⟨w,values,z,y.first,z',y.second⟩

def lifted (p : Params b 0 d agr) (ys : Matrix (2^b) r)
    (y : Replies r) (tail : Head d agr bs) :
    Opening (Code.fromParams p) ys (liftedBill r bs) where
  program w values :=
    let a := Code.fromParams p
    (HayateRowScript.point a ys tail.small).bind fun z =>
      (HayateRowScript.point a ys tail.small).bind fun z' =>
        let u := data w values y z z'
        (HayateRowScript.program a ys (u.gaps d) (Nat.pow_le_pow_right (by decide) p.width)).bind
          fun v => tail.program p (mix ys (scalar ∘ v.raw))
            (u.combined d (scalar ∘ v.raw) (scalar v.g) (scalar v.h))
  recover := by
    intro log ok w values safe run accept
    obtain ⟨z,hz,more⟩ := Runs.bind run
    obtain ⟨z',hz',more⟩ := Runs.bind more
    obtain ⟨v,hv,more⟩ := Runs.bind more
    let u := data w values y z z'
    have pass : u.verified (Code.fromParams p) ys log v.raw v.g v.h :=
      ⟨Runs.small hz,Runs.small hz',HayateRowScript.recorded _ _ _ _ hv,
        tail.recorded _ _ more accept⟩
    obtain ⟨t,ht,h,_⟩ := u.recover _ _ safe pass
    exact ⟨t,ht,h⟩

end
end FormalProof4FHE.HasteBoots.HayateOpeningScript
