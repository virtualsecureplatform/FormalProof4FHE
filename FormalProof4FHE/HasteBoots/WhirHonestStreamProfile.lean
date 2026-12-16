module
public import FormalProof4FHE.HasteBoots.WhirHonestLayoutRisk

@[expose] public section
/-! Transfer an accepted case to the shared PBS analysis even when its budget and claim vary. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStreamProfile
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirLogSelection (Case)
open WhirPbsRelation (inconsistent)
open WhirHonestAdaptivePlan (cost value)
open WhirHonestAdaptiveClaims (completed sound)
open WhirHonestOuterRun (core raw)
open WhirHonestAdaptiveVerifier (Selection)
noncomputable section

structure Profile where
  br : WhirLookupRegistration.Setup
  ks : WhirLookupRegistration.Setup
  index : ℕ
  n : ℕ
  m : ℕ
  k : ℕ
  nz : NeZero k
  pow18 : Bool
  d : Digest
  ctx : Digest

def profile (c : Case) : Profile :=
  ⟨c.br,c.ks,c.index,c.n,c.m,c.k,c.nz,c.pow18,c.d,c.ctx⟩

abbrev Choice (r : Profile) := Selection r.br r.ks r.index r.n r.m r.k

def window (n : ℕ) := 2^140 / max 1 n

theorem size (n : ℕ) : window n * n ≤ 2^140 :=
  (Nat.mul_le_mul_left _ (le_max_right 1 n)).trans (Nat.div_mul_le_self _ _)

def Covers (r : Profile) (c : Case) (s : Choice r) :=
  let _ := r.nz
  ∀ w ∈ inconsistent c,
    cost (core r.pow18 r.d r.ctx (window r.n) s) w ≤ c.budget ∧
    ∃ a, completed r.pow18 r.d r.ctx (window r.n) s w a ∧ ¬ sound s a

theorem passed (c : Case) (w : World) (v : WhirForkVerifier.Result c.k)
    (hit : value (WhirStatement.verifier c) w = some v) :
    c.budget ≤ 2^46 ∧ c.budget ≤ window c.n ∧ value (raw c) w = some v := by
  unfold WhirStatement.verifier at hit
  dsimp only at hit
  split at hit
  · rename_i check
    obtain ⟨hb,hn,_⟩ := (WhirGuardedWitness.exact_check c.l c.z c.d c.budget c.n).mp check
    refine ⟨hb,(Nat.le_div_iff_mul_le (by omega : 0 < max 1 c.n)).mpr ?_,hit⟩
    rcases le_total 1 c.n with h | h
    · rwa [max_eq_right h]
    · rw [max_eq_left h,Nat.mul_one]
      exact hb.trans (by decide)
  · cases hit

private theorem cover (c : Case) (hl : 0 < c.gl) (hr : 0 < c.gr) :
    Covers (profile c) c (WhirHonestAdaptiveWire.wire c hl hr) := by
  let _ := c.nz
  rintro w ⟨a,p,o,hit,x,reg,wrong⟩
  obtain ⟨_,le,ok⟩ := passed c w (a,p,o) hit
  have h := WhirHonestOuterRun.accepted c hl hr w (a,p,o) ok
  rw [WhirPrefixCongruence.done,WhirHonestOuterRun.reindex _ _ _ _ (window c.n)] at h
  refine ⟨h.1,a,⟨p,o,?_⟩,fun yes => wrong (yes x reg)⟩
  rw [WhirPrefixCongruence.done]
  exact ⟨h.1.trans le,h.2⟩

theorem existsChoice (r : Profile) (c : Case) (eq : profile c = r)
    (w : World) (h : w ∈ inconsistent c) : ∃ s : Choice r, Covers r c s := by
  subst r
  let _ := c.nz
  obtain ⟨a,p,o,hit,_⟩ := h
  have ok := (passed c w (a,p,o) hit).2.2
  obtain ⟨hl,hr,_⟩ := (WhirInputAudit.accepted c.l c.z c.pow18 c.d c.budget c.fuel c.attempts
    c.mode c.reg c.ctx c.left c.right c.x c.y c.lc c.rc w (a,p,o)).mp ok
  exact ⟨_,cover c hl hr⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestStreamProfile
