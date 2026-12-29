module
public import FormalProof4FHE.HasteBoots.HayateRustBreach

@[expose] public section
/-!
# Fixed-parameter bounds for the four source inspection cases

The main and switching schemas agree with those of the native PQ128
theorem. The two single-gate cases have no stack variables. The batch
cases use the same gate count and bit width on both sides.
-/
namespace FormalProof4FHE.HasteBoots.HayateRustSoundness

open HayateRustBreach (Resolves bound failure)
open HayateRustEnvelope (Bounded)
open HayateRustInspection (Inspected Passed)
open HayateSecurity (fails)
open HayateLocations (count)
open HayatePublicStart (verifier start)
open HayateQueryEvents (Within)
open HayateReference (finish)
open HayateParameterBytes (parameters)
open HayatePreprocess (Setup cost)
open HayatePreprocessed (State)
open HayateLoggedReader (rotate switch)
open HayateStatementReader (rotation switching)
open HayateStatementWords (Key)
open HayateByteDomain (D X)
open HayateCircuit (Claim)
open HayateObserved (Packet)
open HayateNative (Batch Fused Prefixed Switching)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open HayateClean (Work)
open HayateLong (Circuit)
open HayateCommands (Driver)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3900000
set_option maxRecDepth 27000

variable {n g h : ℕ} (prof : Protocol16BlowupProfile) (key : Key) (domain : 34 ≤ n)

theorem equal {a b : Batch} (count : a.gates = b.gates) (bits : a.bits = b.bits) : a = b := by
  cases a
  cases b
  simp only [Batch.gates,Nat.succ.injEq] at count
  congr

theorem many (u : Batch) : u.gates ≠ 1 := by
  have := u.multiple
  unfold Batch.gates
  omega

theorem readOne16 :
    Resolves .fused (by decide) (by decide)
      (HayateClaimRoles.one16 (g := g) prof
        (rotate 0 (rotation .fused 1 (by decide) key)))
      (HayateClaimRoles.oneKey (g := h) prof (by decide : 162 ≤ 138*1024+192) false
        (switch .fused 0 (switching .fused 1 (by decide) key)))
      domain key 0 g h := by
  intro book setup c t t' ok
  suffices ∀ {k e} {d : Claim k}
      {l : HayateAuthenticated.Main prof (count .fused k)}
      {r : HayateAuthenticated.Key prof k},
      Inspected domain book g h prof key setup .fused k e d l r →
      k = 1 → e = 0 → HEq d c → HEq l t → HEq r t' → _ from
    this ok rfl rfl HEq.rfl HEq.rfl HEq.rfl
  intro k e d l r seen gates bits hc hl hr
  cases seen with
  | one16 q q' passed =>
      cases hc; cases hl; cases hr
      exact ⟨q,q',passed⟩
  | @fused a _ _ _ q q' passed =>
      exact False.elim (many a gates)

theorem readBatch16  (u : Batch) :
    Resolves .fused u.limits.2.1 u.size
      (HayateClaimRoles.fused (g := g) prof u
        (rotate u.bits (rotation .fused u.gates u.size key)))
      (HayateClaimRoles.keys (g := h) prof u u.limits.2.1 false
        (switch .fused u.bits (switching .fused u.gates u.size key)))
      domain key u.bits g h := by
  intro book setup c t t' ok
  suffices ∀ {k e} {d : Claim k}
      {l : HayateAuthenticated.Main prof (count .fused k)}
      {r : HayateAuthenticated.Key prof k},
      Inspected domain book g h prof key setup .fused k e d l r →
      k = u.gates → e = u.bits → HEq d c → HEq l t → HEq r t' → _ from
    this ok rfl rfl HEq.rfl HEq.rfl HEq.rfl
  intro k e d l r seen gates bits hc hl hr
  cases seen with
  | one16 q q' passed =>
      exact False.elim (many u gates.symm)
  | @fused a _ _ _ q q' passed =>
      cases equal gates bits
      cases hc; cases hl; cases hr
      exact ⟨q,q',passed⟩

theorem readOne17 :
    Resolves .prefixed (by decide) (by decide)
      (HayateClaimRoles.one17 (g := g) prof
        (rotate 0 (rotation .prefixed 1 (by decide) key)))
      (HayateClaimRoles.oneKey (g := h) prof (by decide : 156 ≤ 138*1024+192) true
        (switch .prefixed 0 (switching .prefixed 1 (by decide) key)))
      domain key 0 g h := by
  intro book setup c t t' ok
  suffices ∀ {k e} {d : Claim k}
      {l : HayateAuthenticated.Main prof (count .prefixed k)}
      {r : HayateAuthenticated.Key prof k},
      Inspected domain book g h prof key setup .prefixed k e d l r →
      k = 1 → e = 0 → HEq d c → HEq l t → HEq r t' → _ from
    this ok rfl rfl HEq.rfl HEq.rfl HEq.rfl
  intro k e d l r seen gates bits hc hl hr
  cases seen with
  | one17 q q' passed =>
      cases hc; cases hl; cases hr
      exact ⟨q,q',passed⟩
  | @prefixed a _ _ _ q q' passed =>
      exact False.elim (many a gates)

theorem readBatch17  (u : Batch) :
    Resolves .prefixed u.limits.2.2 u.size
      (HayateClaimRoles.prefixed (g := g) prof u
        (rotate u.bits (rotation .prefixed u.gates u.size key)))
      (HayateClaimRoles.keys (g := h) prof u u.limits.2.2 true
        (switch .prefixed u.bits (switching .prefixed u.gates u.size key)))
      domain key u.bits g h := by
  intro book setup c t t' ok
  suffices ∀ {k e} {d : Claim k}
      {l : HayateAuthenticated.Main prof (count .prefixed k)}
      {r : HayateAuthenticated.Key prof k},
      Inspected domain book g h prof key setup .prefixed k e d l r →
      k = u.gates → e = u.bits → HEq d c → HEq l t → HEq r t' → _ from
    this ok rfl rfl HEq.rfl HEq.rfl HEq.rfl
  intro k e d l r seen gates bits hc hl hr
  cases seen with
  | one17 q q' passed =>
      exact False.elim (many u gates.symm)
  | @prefixed a _ _ _ q q' passed =>
      cases equal gates bits
      cases hc; cases hl; cases hr
      exact ⟨q,q',passed⟩

variable {l : ℕ} {S B : Type} [Fintype B] [DecidableEq B]
    (d : Setup → Driver S) (p : Circuit n l B) (steps q : ℕ)
    (init : Work (D n) (X n) B → S) (limit : 1830 ≤ n) (hq : q ≤ 2^64) (calls : ℕ) (hc : calls ≤ 2^40)

include limit hq hc

theorem one16 :
    Bounded p q (HayateConcrete.error q calls)
      (failure domain prof key .fused 1 0 g h calls d steps init) := by
  refine bound .fused _ _ _ _ domain key 0 rfl rfl limit d p steps q init calls g h
    (readOne16 prof key domain)
    (by intro db fin le c z l ok; exact ok)
    (by intro db fin le c z l ok; exact ok)
    (by decide) (by decide)
    (HayateDrawCharges.one16 prof) ?_ ?_ ?_
  · exact fun t w _ _ _ ok => HayateNativeLeaves.one16 (pr := parameters prof)
      (a := rotation .fused 1 (by decide) key) t.1 t.2 w ok
  · exact fun t w _ _ _ ok => HayateNativeLeaves.oneKey (pr := parameters prof)
      (a := switching .fused 1 (by decide) key) (v := .fused)
      t.1 t.2 (by decide : 162 ≤ 138*1024+192) false w ok
  intro out accept cap ok
  exact HayateConcrete.one16 _ p (cost prof + steps) q _ accept domain hq calls hc cap prof out ok

theorem protocol16 (u : Batch) :
    Bounded p q (HayateConcrete.error q calls)
      (failure domain prof key .fused u.gates u.bits g h calls d steps init) := by
  refine bound .fused _ _ _ _ domain key u.bits rfl rfl limit d p steps q init calls g h
    (readBatch16 prof key domain u)
    (by intro db fin le c z l ok; exact ok)
    (by intro db fin le c z l ok; exact ok)
    (by have := u.limits.1; omega) (by have := u.limits.1; omega)
    (HayateDrawCharges.protocol16 prof u) ?_ ?_ ?_
  · exact fun t w _ _ _ ok => HayateNativeLeaves.fused (pr := parameters prof)
      (a := rotation .fused u.gates u.size key) u t.1 t.2 w ok
  · exact fun t w _ _ _ ok => HayateNativeLeaves.keys (pr := parameters prof)
      (a := switching .fused u.gates u.size key) (v := .fused) u
      t.1 t.2 u.limits.2.1 false w ok
  intro out accept cap ok
  exact HayateConcrete.protocol16 _ p (cost prof + steps) q _ accept domain hq calls hc cap prof u out ok

theorem one17 :
    Bounded p q (HayateConcrete.error q calls)
      (failure domain prof key .prefixed 1 0 g h calls d steps init) := by
  refine bound .prefixed _ _ _ _ domain key 0 rfl rfl limit d p steps q init calls g h
    (readOne17 prof key domain)
    (by intro db fin le c z l ok; exact ok)
    (by intro db fin le c z l ok; exact ok)
    (by decide) (by decide)
    (HayateDrawCharges.one17 prof) ?_ ?_ ?_
  · exact fun t w _ _ _ ok => HayateNativeLeaves.one17 (pr := parameters prof)
      (a := rotation .prefixed 1 (by decide) key) t.1 t.2 w ok
  · exact fun t w _ _ _ ok => HayateNativeLeaves.oneKey (pr := parameters prof)
      (a := switching .prefixed 1 (by decide) key) (v := .prefixed)
      t.1 t.2 (by decide : 156 ≤ 138*1024+192) true w ok
  intro out accept cap ok
  exact HayateConcrete.one17 _ p (cost prof + steps) q _ accept domain hq calls hc cap prof out ok

theorem protocol17 (u : Batch) :
    Bounded p q (HayateConcrete.error q calls)
      (failure domain prof key .prefixed u.gates u.bits g h calls d steps init) := by
  refine bound .prefixed _ _ _ _ domain key u.bits rfl rfl limit d p steps q init calls g h
    (readBatch17 prof key domain u)
    (by intro db fin le c z l ok; exact ok)
    (by intro db fin le c z l ok; exact ok)
    (by have := u.limits.1; omega) (by have := u.limits.1; omega)
    (HayateDrawCharges.protocol17 prof u) ?_ ?_ ?_
  · exact fun t w _ _ _ ok => HayateNativeLeaves.prefixed (pr := parameters prof)
      (a := rotation .prefixed u.gates u.size key) u t.1 t.2 w ok
  · exact fun t w _ _ _ ok => HayateNativeLeaves.keys (pr := parameters prof)
      (a := switching .prefixed u.gates u.size key) (v := .prefixed) u
      t.1 t.2 u.limits.2.2 true w ok
  intro out accept cap ok
  exact HayateConcrete.protocol17 _ p (cost prof + steps) q _ accept domain hq calls hc cap prof u out ok

theorem fixed (ver : HayateLocations.Version) (k : ℕ) (pos : 1 ≤ k) (small : k ≤ 1024) :
    Bounded p q (HayateConcrete.error q calls)
      (failure domain prof key ver k (Nat.clog 2 k) g h calls d steps init) := by
  cases k with
  | zero => omega
  | succ pred =>
    by_cases single : pred = 0
    · subst pred
      rw [Nat.clog_one_right]
      cases ver
      · exact one16 prof key domain d p steps q init limit hq calls hc
      exact one17 prof key domain d p steps q init limit hq calls hc
    obtain ⟨u,rfl,bits⟩ := HayateRustScript.batch_exists (k := pred) (by omega) small
    rw [← bits]
    cases ver
    · exact protocol16 prof key domain d p steps q init limit hq calls hc u
    exact protocol17 prof key domain d p steps q init limit hq calls hc u

end
end FormalProof4FHE.HasteBoots.HayateRustSoundness
