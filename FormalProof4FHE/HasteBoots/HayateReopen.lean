module
public import FormalProof4FHE.HasteBoots.HayateReverify

@[expose] public section
/-!
# A single compact check for each HayateBoots packet

The verifier first checks the base tables and all extension paths
against its partial hash table. The same check holds when the
received words are taken from any extension of that table.
-/
namespace FormalProof4FHE.HasteBoots.HayateReopen

open HayateGoldSix (K)
open HayateProfiles (Tape)
open HayateCandidates (Row)
open HayateAuthenticated (Main Key)
open HayateReplayPaths (Replays last)
open HayateReverify (Keeps step opened point wide)
open HayateTerminal (first second)
open HayateRecheck (initial verified)
open HayateDraws (rows)
open WhirMultiProof (Cache)
open WhirCacheAgreement (Extends)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 22000

variable {prof : Protocol16BlowupProfile} {r g : ℕ} {old final : Cache}
    (le : Extends old final) (m : Main prof r) (v : Key prof g) (small : g ≤ 1024)
include le

theorem rotation (coeff : Fin r → K) :
    Replays old final (m.auth coeff) ((first final m).auth coeff) := by
  apply HayateReplayPaths.next
  · exact ⟨rfl,rfl,fun _ ok => initial le m.blocks ok⟩
  apply HayateReplayPaths.next
  · exact ⟨rfl,rfl,fun _ ok => verified le ok final⟩
  apply HayateReplayPaths.next
  · exact ⟨rfl,rfl,fun _ ok => verified le ok final⟩
  apply last
  exact ⟨rfl,rfl,fun _ ok => verified le ok final⟩

theorem switching (eta : K) :
    Replays old final (v.auth eta) ((second final v).auth eta) := by
  apply HayateReplayPaths.next
  · exact ⟨rfl,rfl,fun _ ok => initial le v.blocks ok⟩
  apply HayateReplayPaths.next
  · exact ⟨rfl,rfl,fun _ ok => verified le ok final⟩
  apply last
  exact ⟨rfl,rfl,fun _ ok => verified le ok final⟩

theorem main_open (w : Row) (values : Fin r → K) :
    Keeps old final (m.opening w values) ((first final m).opening w values) := by
  apply step
  · exact point
  intro z
  apply step
  · exact point
  intro z'
  apply step
  · intro l
    rw [rows,rows]
  intro u
  apply opened
  exact rotation le m _

theorem key_open (w : Row) (values : Fin (26*g+13) → K) :
    Keeps old final (v.opening small w values) ((second final v).opening small w values) := by
  apply step
  · exact wide
  intro c
  apply opened
  exact switching le v _

theorem main : Keeps old final m.check (first final m).check :=
  HayateReverify.stage m.stage (first final m).stage.code (first final m).stage.ys
    (first final m).stage.opening m.opening (first final m).opening (main_open le m)

theorem key : Keeps old final (v.check small) ((second final v).check small) :=
  HayateReverify.stage (v.stage small) ((second final v).stage small).code
    ((second final v).stage small).ys ((second final v).stage small).opening
    (v.opening small) ((second final v).opening small) (key_open le v small)

end
end FormalProof4FHE.HasteBoots.HayateReopen
