module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeMaskCost
public import FormalProof4FHE.HasteBoots.WhirHonestNativeMaskBudget

@[expose] public section
/-! The two oracle programs whose coverage suffices to make the selected proof generator return. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeMaskTrace
open InputIndexedOracle NativeTranscript
open OracleProgram (Program)
open NativeRootMessage (Digest)
open WhirHonestDrawSelector (Task)
open WhirHonestAdaptivePlan (value cost)
open WhirHonestChain (Nonces)
open WhirHonestCovered (Enough)
open WhirHonestMining (Good)
open WhirForkExecution (Check)
open WhirPreludeTrace (events)
open WhirFixedAssignment (Fixed compiled)
open WhirHonestQuerySchedule (Job)
open WhirHonestCompleteInstalled (target selected)
open WhirHonestCompiledFields (br ks)
open WhirHonestPackageSampler (left right)
open WhirHonestLayout (standalone)
open WhirHonestHeader (Header)
open WhirHonestCompleteResponse (config rows)
open WhirHonestNativeMaskIssue (proof available)
open WhirHonestCompleteMine (mine)
open WhirHonestDrawHeader (choose)
open WhirForkPath (Public)
open WhirGoldFour (K)
noncomputable section

structure Programs (n m k : ℕ) where
  draw : Program (Task n m k)
  post : Check Nonces

def Safe {n m k : ℕ} [NeZero k] (pr : Digest) (fuel : ℕ) (w : World) (p : Programs n m k) :=
  WhirHonestDrawRisk.good pr fuel w (value p.draw w) ∧
  ∃ log, (events w p.post).Sublist log ∧ Enough w log pr fuel

def Small {n m k : ℕ} (w : World) (p : Programs n m k) :=
  cost p.draw w ≤ 2^29 ∧ cost p.post w ≤ 2^29

private theorem unpack {n m k : ℕ} [NeZero k] (pr : Digest) (fuel : ℕ) (w : World)
    (p : Program (Task n m k)) (q : Check Nonces) (ok : Safe pr fuel w ⟨p,q⟩) :
    WhirHonestDrawRisk.good pr fuel w (value p w) ∧
      ∃ log, (events w q).Sublist log ∧ Enough w log pr fuel := ok

private theorem pack {n m k : ℕ} (w : World)
    (p : Program (Task n m k)) (q : Check Nonces)
    (eq : (OracleProgram.run p (WhirSharedMachine.shared w)).run.2.length =
      WhirHonestFourRoots.budget standalone)
    (ok : cost q w ≤ 2^29) : Small w ⟨p,q⟩ :=
  ⟨eq.le.trans (WhirHonestFourRoots.standalone.le.trans (by decide)),ok⟩

section
variable (w : World) (c : WhirLogSelection.Case) (ref : Public c.n c.m c.k)
    (h : Header) (a b d : WhirOtp.Memory) (v : ℕ → K)
local notation "A" => config c ref

def bundle : Programs c.n c.m c.k :=
  ⟨choose A standalone c h a b d v, mine A standalone c h a b d v⟩

theorem complete (pre : WhirHonestCompleteMine.Ready A standalone c h a b d w)
    (pos : 0 < c.fuel) (nonce : Good (if c.pow18 then 18 else 17) 267 w)
    (safe : let _ := c.nz
            Safe c.d c.fuel w (bundle c ref h a b d v)) :
    WhirHonestNativeMaskMint.proof c ref standalone h a b d v w ≠ none := by
  let _ := c.nz
  obtain ⟨draw,log,cover,enough⟩ := unpack c.d c.fuel w (choose A standalone c h a b d v)
    (mine A standalone c h a b d v) safe
  exact WhirHonestNativeMaskMined.returns standalone c h a b d v w ref
    WhirHonestParent.early pos pre draw log cover enough nonce

theorem cheap (fuel : c.fuel = 9) (dim : c.k = 11) :
    Small w (bundle c ref h a b d v) := by
  exact pack w (choose A standalone c h a b d v) (mine A standalone c h a b d v)
    (WhirHonestDrawHeader.selected A standalone c h a b d v w WhirHonestParent.early).2
    (WhirHonestNativeMaskCost.numeric A c h a b d v w (WhirMainStages.bits c.pow18) fuel dim)
end

variable (w : World) (u : Fixed) (j : Job u) (ref : Public u.base.n u.base.m u.base.k)
    (h : Header) (v : ℕ → K)
local notation "A" => config u.base ref
local notation "V" => target A standalone u w j
local notation "X" => selected u w j
local notation "B" => br V (left X)
local notation "D" => ks V (right X)

def programs : Programs u.base.n u.base.m u.base.k :=
  bundle (compiled V) ref h u.aux B D v

theorem returns (pre : available w u j ref standalone h)
    (pos : 0 < u.base.fuel) (nonce : Good (if u.base.pow18 then 18 else 17) 267 w)
    (safe : let _ := u.base.nz
            Safe u.base.d u.base.fuel w (programs w u j ref h v)) :
    proof w u j ref standalone h v ≠ none := by
  exact complete w (compiled V) ref h u.aux B D v pre pos nonce safe

theorem costAt (fuel : u.base.fuel = 9) (dim : u.base.k = 11) :
    Small w (programs w u j ref h v) := by
  exact cheap w (compiled V) ref h u.aux B D v fuel dim

open WhirHonestNativeSeed (Recipe setup ready)
open WhirHonestNativePublic (Trusted)
open WhirPbsRows (Ciphertext)
open WhirHonestCompleteCollect (base chosen)
open WhirHonestQueryInputs (fixed)
open WhirHonestNativeMaskSubmit (ReadyAt generate)
variable (t : Trusted) (x y : Ciphertext 728) (r : Recipe)
local notation "Q" => setup t x y r
local notation "ok" => ready t x y r
local notation "F" => fixed (base Q ok)
local notation "J" => chosen Q ok w

def actual : Programs r.c.n r.c.m r.c.k := programs w F J (rows r.c) h v

theorem small : Small w (actual w h v t x y r) :=
  costAt w F J (rows r.c) h v r.fuel r.dim

theorem succeeds (pre : ReadyAt t x y r w h)
    (nonce : Good (if r.c.pow18 then 18 else 17) 267 w)
    (safe : let _ := r.c.nz
            Safe r.c.d r.c.fuel w (actual w h v t x y r)) :
    generate t x y r w h v ≠ none :=
  returns w F J (rows r.c) h v pre (show 0 < r.c.fuel by rw [r.fuel]; decide) nonce safe
end
end FormalProof4FHE.HasteBoots.WhirHonestNativeMaskTrace
