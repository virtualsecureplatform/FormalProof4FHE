module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeMaskTrace
public import FormalProof4FHE.HasteBoots.WhirHonestNativeRecover

@[expose] public section
/-! The opening sides play no role in auxiliary sampling. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeMaskErase
open InputIndexedOracle NativeTranscript
open WhirFixedAssignment (Fixed compiled)
open WhirHonestQuerySchedule (Job)
open WhirHonestPackageSampler (left right)
open WhirHonestCompiledFields (br ks)
open WhirHonestNativeMaskTrace (bundle programs)
open WhirHonestLayout (standalone)
open WhirHonestHeader (Header)
open WhirHonestCompleteResponse (config)
open WhirForkPath (Public)
open WhirGoldFour (K)
noncomputable section

open WhirTableInput (Side)
variable (c : WhirLogSelection.Case) (ref : Public c.n c.m c.k)
    (h : Header) (a b d : WhirOtp.Memory) (v : ℕ → K)
    (l : Side c.gl) (r : Side c.gr)

theorem erase :
    bundle {c with left := l, right := r} ref h a b d v = bundle c ref h a b d v := by
  rfl

section
variable (u : Fixed) (j : Job u) (w : World) (s : Side u.base.gl) (z : Side u.base.gr)

def changeSides : Fixed := { u with base := {u.base with left := s, right := z} }

def move : Job (changeSides u s z) := ⟨j.key,j.seed,j.h,j.b,j.d,j.pos,⟨j.room.row,j.room.gate⟩⟩

open WhirHonestCompleteInstalled (target selected)
open WhirHonestCompleteResponse (rows)
local notation "V" => target (config u.base (rows u.base)) standalone u w j
local notation "X" => selected u w j

theorem same :
    programs w (changeSides u s z) (move u j s z) (rows (changeSides u s z).base) h v =
    programs w u j (rows u.base) h v := by
  exact erase (compiled V) (rows u.base) h u.aux (br V (left X)) (ks V (right X)) v s z
end
end
end FormalProof4FHE.HasteBoots.WhirHonestNativeMaskErase
