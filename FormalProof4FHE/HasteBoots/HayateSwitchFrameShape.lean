module
public import FormalProof4FHE.HasteBoots.HayateSwitchFrameLoad

@[expose] public section
/-! The checked dimensions of the release program are exactly the
preflight predicate of the projected verifier model. This statement is
uniform over the contents and every later call handler. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

variable {X : Type}
open HayateDesign
open HayateGoldSix (K)
open NativeRootMessage (Digest)
open Wire Wire.Replay
variable {H : Type}
variable (arg : Rust.Public) (pf : Rust.Proof) (data : Payload X)
    (a : Setup) (vm : Machine X H) (h t : H)


theorem shaped :
    (load arg pf data).checked ↔
      arg.targets.length = 2^depth (stageNumber arg.role 0) ∧
      arg.weights.length = (stage (stageNumber arg.role 0)).K ∧
      pf.roots.val.length = (links arg.role+1+2^64-1) % 2^64 ∧
      pf.table.val.length = (stage (stageNumber arg.role (links arg.role))).K ∧
      pf.rounds.val.map Rust.Round.sizes = lengths arg.role := by
  rw [Args.checked,← sizes arg pf data]
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  exact and_left_comm.trans (and_congr Iff.rfl and_left_comm)

def preflight :=
  if arg.role then Rust.preflight (rotation (E := K) liveRoots a) arg pf
  else Rust.preflight (switching (E := K) liveRoots a) arg pf

theorem preflight_iff : (load arg pf data).checked ↔ preflight arg pf a := by
  obtain ⟨key,k,main,m⟩ := Rust.live_shape a
  rw [shaped,preflight]
  cases arg.role
  · simp only [Bool.false_eq_true,ite_false,Rust.preflight_iff,key,k,length_table.1]
    rfl
  simp only [ite_true,Rust.preflight_iff,main,m,length_table.2]
  rfl

theorem reaches_tape :
    accepts vm 0 ((load arg pf data).init h) t ↔
      preflight arg pf a ∧ accepts vm 50 (atTape vm (load arg pf data) h) t := by
  rw [checked_iff vm _ h t (valid_rows arg pf data),preflight_iff arg pf data a]

theorem submit_iff : preflight arg pf a ↔ ∃ out, Rust.submit a arg pf = some out := by
  simp only [preflight,Rust.submit,Rust.admitPacket]
  split <;> split <;> simp_all

theorem returns_packet (ok : accepts vm 0 ((load arg pf data).init h) t) :
    ∃ out, Rust.submit a arg pf = some out :=
  (submit_iff arg pf a).mp ((reaches_tape arg pf data a vm h t).mp ok).1

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
