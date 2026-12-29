module
public import FormalProof4FHE.HasteBoots.HayateBundles

@[expose] public section
/-!
# Initial opening of the switching tables

A single η is used for the received word and for the claimed values.
The joint list is fixed before η and before the point to be opened.
-/
namespace FormalProof4FHE.HasteBoots.HayateKey

open HayateGoldSix (K)
open HayateProfiles (Tape)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile keyEtaLimit)
open HayateEta (beta first maxDegree)
open HayateBundles HayateCandidates HayateSumcheck HayateChecks HayateWhir
open HayateQuantumFold (scalar)
open WhirEtaAgreement (batch)
open WhirAuxLinear (combine)
open WhirBooleanRows (weight)
open Polynomial Finset
open scoped Classical
noncomputable section

set_option maxHeartbeats 1400000
set_option maxRecDepth 36000

variable (prof : Protocol16BlowupProfile) {g : ℕ}

abbrev size := 2^(11+beta prof)

def params : HayateFold.Params (11+beta prof) 0 11 (LiftWhirAndGkr.round7AgreementUpper (beta prof)) :=
  ⟨first prof,by cases prof <;> decide +kernel,by omega⟩

def code : Code (size prof) 11 := Code.fromParams (params prof)

variable (ys : Matrix (size prof) (26*g+13)) (w : Row) (claims : Fin (26*g+13) → K)

def combined (z : K) : Claim := ⟨w,combine claims z⟩

def resolved := ∃ v ∈ (code prof).list ys, ∀ j, weight 11 w (v j) = claims j

theorem bound (small : g ≤ 1024) :
    ∃ exc : Finset K, exc.card ≤ keyEtaLimit ∧
    ∀ z ∉ exc, (combined w claims z).holds ((code prof).book (batch ys z)) →
      resolved prof ys w claims := by
  let a := code prof
  obtain ⟨exc,hc,good⟩ := HayateEta.unbatch prof (δ := 26*g+12) (by omega)
    (by unfold maxDegree; omega) a.xs a.inj ys (weight 11 w) claims
  refine ⟨exc,hc,?_⟩
  rintro z outside ⟨p,hp,ok⟩
  have ⟨deg,many⟩ := a.many hp
  obtain ⟨u,_,valid,agree⟩ := good z outside p deg many ok
  refine ⟨u,(a.mem ys u).mpr ⟨fun i => (valid i).1,_,many,?_⟩,fun i => (valid i).2⟩
  exact fun i hi => (agree i).mp (mem_filter.mp hi).2

variable (small : g ≤ 1024)

def bad (z : K) := z ∈ (bound prof ys w claims small).choose

def test : Test :=
  Test.field (bad prof ys w claims small) (by
    have h := (bound prof ys w claims small).choose_spec.1
    unfold bad
    simpa using h.trans (by decide : keyEtaLimit ≤ 2^115))

def verified (log : Log) (raw : Tape) :=
  log raw (draw (bad prof ys w claims small)) ∧
  Chain log (combined w claims (scalar raw)) ((code prof).book (batch ys (scalar raw)))

theorem recover {log : Log} {raw : Tape} (safe : Safe log)
    (pass : verified prof ys w claims small log raw) : resolved prof ys w claims :=
  (bound prof ys w claims small).choose_spec.2 _ (safe.scalar pass.1) (HayateWhir.recover safe pass.2)

end
end FormalProof4FHE.HasteBoots.HayateKey
