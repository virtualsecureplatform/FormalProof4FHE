module
public import FormalProof4FHE.HasteBoots.HayateJointKeys
public import FormalProof4FHE.HasteBoots.HayateJointIssued

@[expose] public section
/-! Public key evidence for a typed packet. Both the packet
width and the order of the rows come from the checked directory.
All checks use ordinary hash queries and public inputs. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open Wire Wire.Replay HayateDesign NativeFields
open NativeRootMessage (Digest)
open WhirTableSlots (Tables)
open HayateSide (Memory)
open HayateConsistency (Log seen)
open HayateDatabase (cache)
open Wire.Replay.Honest (Stored tree root)
open HayateGoldSix (K)
set_option maxRecDepth 18000
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 1024

variable {X : Type} {enc : X ↪ Bytes} {log : Log X} {d : Memory X}
    {a : Setup} {i : Fin 6} {t cap r : ℕ} {H : Hash}

namespace PublicRows

open HayateAffine (Public)
open Directory (layout)
open Verifier (Packet)

abbrev Keyed := Σ n, Joint.Layout n × Public n

/-- Simultaneously identify the key slots and transport the public
row assignment along the checked physical size. -/
def registration (a : Setup) (i : Fin 6) (H : Hash) (enc : X ↪ Bytes) (log : Log X)
    (l : Joint.Layout r) (pub : Public r) :=
  ∃ t cap, ∃ u : Tables t, ∃ ok : WhirTableSlots.Valid u cap, ∃ fit : cap < 2^64,
    Directory.resolve u ok fit H ∧ logged enc log H (Directory.queries u ok fit H) ∧
      ∃ labels, trusted a i u ok H enc log labels ∧
        (⟨_,layout u ok,labels⟩ : Keyed) = ⟨r,l,pub⟩

theorem registered {l : Joint.Layout r} {pub : Public r}
    (reg : registration a i H enc log l pub)
    (recorded : seen log d) (rest : SetupTail) (free : d.CollisionFree) :
    Circuit.pinned a i (l.source i (frozen enc rest d free).cache) pub := by
  obtain ⟨_,_,_,_,_,ok,calls,_,known,eq⟩ := reg
  obtain ⟨rfl,h⟩ := Sigma.mk.inj eq
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (eq_of_heq h)
  exact pinned ok calls known recorded rest free

variable {q : Plan K} {tail : Route q} {pf : Packet i tail} {dense : ℕ}

def assign {r n : ℕ} (h : r = n) (pub : Public n) : Public r := fun j => pub (Fin.cast h j)

theorem mark {l : Joint.Layout r} {n : ℕ} {l' : Joint.Layout n}
    (same : (⟨r,l⟩ : Seed.Output) = ⟨n,l'⟩) (pub : Public n) :
    (⟨r,l,assign (congrArg Sigma.fst same) pub⟩ : Keyed) = ⟨n,l',pub⟩ := by
  cases same
  rfl

theorem from_sent {u : Tables t} (sent : Verifier.Sent dense pf u cap)
    (fit : cap < 2^64) (pub : Public (pf.width.val+1))
    (check : Directory.resolve u (Directory.valid u sent.checks) fit H)
    (calls : logged enc log H (Directory.queries u (Directory.valid u sent.checks) fit H))
    (keys : trusted a i u (Directory.valid u sent.checks) H enc log
      (assign (congrArg Sigma.fst sent.assembled) pub)) :
    pf.issued dense ∧ registration a i H enc log pf.layout pub :=
  ⟨⟨t,cap,u,⟨sent⟩⟩,t,cap,u,Directory.valid u sent.checks,fit,check,calls,_,keys,
    mark sent.assembled pub⟩

end PublicRows

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
