module
public import VCVio.Quantum.VC.Merkle.MultiExtractable
public import FormalProof4FHE.HasteBoots.Protocol17PrefixAndVfheSecurity

@[expose] public section
/-!
# The Merkle error terms for HayateBoots

Use the checked VCVio finite-query multi-extractability theorem for the
indexed ideal Merkle family. A singleton salt models deterministic leaves.
The encoding and the tuple code remain explicit. Implementing this indexed
family and the BCS compiler are separate obligations.
-/
namespace FormalProof4FHE.HasteBoots.HayateMerkle

open Quantum OracleSpec Convexity SaltedMerkle
open Protocol16VirtualAndQromSecurity LiftWhirAndGkr
open scoped ENNReal Classical
noncomputable section

/-- A common monotone envelope for the six combinations of layout and
    blowup at the PQ128 profile. The largest depth is 18 + 3 = 21. -/
def caps (N : ℕ) : MEErrors where
  sim := fun _ => 0
  com := fun t => 240 * ((t : ℝ≥0∞) + 1) / N
  extract := fun _ _ _ n => 8 * (n : ℝ≥0∞) * 2^21 / N
  offline := fun t w _ qs => (160 * w * (t : ℝ≥0∞)^2 + 16 * qs * 21) / N
  online := fun t w _ _ => 240 * w * (t : ℝ≥0∞)^2 / N

theorem monotone (N : ℕ) : (caps N).Monotone := by
  refine ⟨fun _ _ _ => le_rfl, ?_, ?_, ?_⟩
  · intro a b hab
    simp only [caps]
    gcongr
  · intro a b hab
    rcases hab with ⟨ht, hw, _, hq⟩
    simp only [caps]
    gcongr
  · intro a b hab
    rcases hab with ⟨ht, hw, _, _⟩
    simp only [caps]
    gcongr

theorem extraction {N : ℕ} (hN : 0 < N) (n : ℕ) :
    extractErrorBound (Y := Fin N) (2^21) n ≤
      8 * (n : ℝ≥0∞) * 2^21 / N := by
  let a := 2 * n * (2 * 2^21 - 1)
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hp : (0 : ℝ) < N := by positivity
  have hb := one_add_mul_le_pow (a := -(N : ℝ)⁻¹)
    (by linarith [inv_le_one_of_one_le₀ hn]) a
  have ha : (a : ℝ) ≤ 8 * (n : ℝ) * 2^21 := by
    exact_mod_cast (show a ≤ 8 * n * 2^21 by unfold a; omega)
  have h : 1 - (1 - (N : ℝ)⁻¹)^a ≤ 8 * (n : ℝ) * 2^21 / N := by
    rw [sub_eq_add_neg (1 : ℝ) ((N : ℝ)⁻¹), div_eq_mul_inv]
    linarith [mul_le_mul_of_nonneg_right ha (inv_nonneg.mpr hp.le)]
  unfold extractErrorBound
  rw [Fintype.card_fin]
  refine (ENNReal.ofReal_le_ofReal h).trans_eq ?_
  rw [ENNReal.ofReal_div_of_pos hp, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num)]
  simp

/-- Pointwise domination also holds for fractional query masses. -/
theorem merkle_le {N : ℕ} (hN : 0 < N) : merkleErrors N 21 ≤ caps N := by
  refine ⟨fun _ => le_rfl, ?_, fun _ _ _ n => extraction hN n, ?_, ?_⟩
  · intro t
    simp only [merkleErrors, caps, comErrorBound, Fintype.card_fin]
    refine (min_le_right _ _).trans ((mul_le_mul' le_rfl (min_le_right _ _)).trans ?_)
    rw [div_eq_mul_inv, ← mul_assoc, ← div_eq_mul_inv]
    apply ENNReal.div_le_div_right
    calc
      _ ≤ 24 * (2 * ((t : ℝ≥0∞) + 1)) := by
        rw [mul_add (2 : ℝ≥0∞), mul_one]
        gcongr
        norm_num
      _ ≤ _ := by rw [← mul_assoc]; gcongr; norm_num
  · intro t w _ qs
    simp only [merkleErrors, caps, merkleOfflineError]
    refine (min_le_right _ _).trans (ENNReal.div_le_div_right (add_le_add ?_ ?_) _)
    · refine (mul_le_mul' le_rfl (min_le_left _ _)).trans ?_
      have hw := min_le_left w (t : ℝ≥0∞)
      have ht : ((t - 1 : ℕ) : ℝ≥0∞) ≤ t := by exact_mod_cast Nat.sub_le t 1
      calc
        _ ≤ 2 * (24 * (t : ℝ≥0∞) * w * t) := by gcongr
        _ = 48 * w * (t : ℝ≥0∞)^2 := by ring
        _ ≤ _ := by gcongr; norm_num
    · push_cast
      rw [← mul_assoc, mul_right_comm, mul_right_comm (16 : ℝ≥0∞)]
      norm_num; gcongr; norm_num
  · intro t w _ _
    simp only [merkleErrors, caps, merkleOnlineError]
    refine (min_le_right _ _).trans (ENNReal.div_le_div_right ?_ _)
    have hw := min_le_left w (t : ℝ≥0∞)
    have ht : ((t - 1 : ℕ) : ℝ≥0∞) ≤ t := by exact_mod_cast Nat.sub_le t 1
    gcongr
    norm_num


/-- Any sequence of main and key trees, with repetitions. Round blocks may
    pack several code symbols per leaf, reducing the required depth. -/
def depth (prof : Protocol16BlowupProfile) (role : Bool) (round dropBits : ℕ) : ℕ :=
  (if role then prof.pq128Schedules.1.roundDomainBits round
   else prof.pq128Schedules.2.roundDomainBits round) - dropBits

theorem depth_le (prof : Protocol16BlowupProfile) (role : Bool) (round dropBits : ℕ) :
    depth prof role round dropBits ≤ 21 := by
  unfold depth
  apply (Nat.sub_le _ _).trans
  split
  · exact (pq128_whir_domain_bound prof round).1
  · exact (pq128_whir_domain_bound prof round).2

universe v w

theorem indexed {X Y Msg Z : Type} {k : ℕ} [Fintype X] [DecidableEq X]
    [Fintype Y] [LinearOrder Y] [AddCommGroup Y]
    [Fintype Msg] [LinearOrder Msg] [Fintype Z] [DecidableEq Z] [AddGroup Z]
    (enc : MerkleTreeHashing.QueryEncoding X Unit Unit (Msg × Unit) Y) (d : Fin k → ℕ)
    (code : TpDCode k (DmOf (fun i => 2 ^ d i) Msg (fun i => Td Y Unit (d i))) Z)
    (hd : ∀ i, d i ≤ 21) :
    IsMultiExtractableWith.{v,w} (fun i => (scheme enc (d i)).toVectorCommitment)
      (compressedVCOracle k X Y) (multiExtract enc d) code (fun _ => tdBot)
      (StdSimplex.barycenter : StdSimplex ℝ (Fin k → X → Y))
      (fun H => (romVCOracle k X Y H).mixedRuntime)
      (caps (Fintype.card Y)) :=
  (isMultiExtractableWith enc d code 21 hd).mono (merkle_le Fintype.card_pos)

set_option exponentiation.threshold 600

abbrev Digest := Fin (2^512)
abbrev Input (Msg : Type) := (Msg × Unit) ⊕ (Digest × Digest)

def encoding (Msg : Type) :
    MerkleTreeHashing.QueryEncoding (Input Msg) Unit Unit (Msg × Unit) Digest :=
  ⟨fun _ => Sum.inl, fun _ => Sum.inr, fun _ => Sum.inl_injective, fun _ => Sum.inr_injective⟩

/-- A concrete ideal instance with no encoding, salt or depth hypothesis.
    Independent oracle indices label the trees. This does not identify
    shared, untagged internal-node calls with independent random functions. -/
theorem pq128_indexed (Msg : Type) [Fintype Msg] [LinearOrder Msg] {k : ℕ}
    (prof : Protocol16BlowupProfile) (role : Fin k → Bool) (round block : Fin k → ℕ) :
    let d := fun i => depth prof (role i) (round i) (block i)
    IsMultiExtractable.{v,w} (fun i => (scheme (encoding Msg) (d i)).toVectorCommitment)
      (fun _ => tdBot)
      (StdSimplex.barycenter : StdSimplex ℝ (Fin k → Input Msg → Digest))
      (fun H => (romVCOracle k (Input Msg) Digest H).mixedRuntime)
      (caps (2^512)) := by
  let d := fun i => depth prof (role i) (round i) (block i)
  let code := TpDCode.ofFintype (k := k)
    (Dm := DmOf (fun i => 2 ^ d i) Msg (fun i => Td Digest Unit (d i)))
  have h := indexed.{v,w} (encoding Msg) d code (fun i => depth_le _ _ _ _)
  rw [show Fintype.card Digest = 2^512 from Fintype.card_fin _] at h
  exact ⟨_, _, _, _, _, _, _, h⟩


/-- Mass constraints from Theorem 11.3. Query mass need not be integral. -/
structure Allocation (t : ℕ) where
  fs : ℝ≥0∞
  vc : ℝ≥0∞
  me : ℝ≥0∞
  budget : fs + vc + me ≤ t

theorem Allocation.fs_le {t : ℕ} (a : Allocation t) : a.fs ≤ t :=
  le_trans (le_add_right (le_add_right le_rfl)) a.budget

theorem Allocation.vc_le {t : ℕ} (a : Allocation t) : a.vc ≤ t :=
  le_trans (le_add_right (le_add_left le_rfl)) a.budget

/-- The named VC mass comes first in VCVio's online bound. The other
    arguments are the extractor and record masses, respectively. -/
def charge (κ : MEErrors) (eps : ℚ) (k t qV qDec qs nY rMin : ℕ)
    (a : Allocation t) : ℝ≥0∞ :=
  let sr := 80 * (↑(t+k+1 : ℕ) : ℝ≥0∞) * (a.fs + k) * ENNReal.ofReal (eps : ℝ) +
    (↑(t+k+1 : ℕ) : ℝ≥0∞) * k / ↑(2^rMin : ℕ)
  let ex := κ.extract (2*t+1) a.vc (a.me + 2*a.fs + 1) nY
  let off := κ.offline (2*t+1) a.vc (a.me + 2*a.fs + 1) qs
  let onl := κ.online (t+1+qV+k+qDec) (a.vc+qDec) (a.me+1) (a.fs+k)
  4*sr + 4*ex + 8*off + 4*onl + 2*(qV : ℝ≥0∞)^2 * κ.com (t+1+k+qV)

theorem charge_mono {κ κ' : MEErrors} (h : κ ≤ κ') (eps : ℚ) (k t qV qDec qs nY rMin : ℕ)
    (a : Allocation t) : charge κ eps k t qV qDec qs nY rMin a ≤
      charge κ' eps k t qV qDec qs nY rMin a := by
  unfold charge
  dsimp only
  exact add_le_add (add_le_add (add_le_add (add_le_add le_rfl
    (mul_le_mul' le_rfl (h.2.2.1 _ _ _ _))) (mul_le_mul' le_rfl (h.2.2.2.1 _ _ _ _)))
    (mul_le_mul' le_rfl (h.2.2.2.2 _ _ _ _))) (mul_le_mul' le_rfl (h.2.1 _))

/-- All feasible real splits are covered by the rational budget in Protocol 16. -/
theorem charge_le {eps : ℚ} (h0 : 0 ≤ eps) (σ k t qV qDec qs nY rMin : ℕ)
    (a : Allocation t) :
    charge (caps (2^σ)) eps k t qV qDec qs nY rMin a ≤ ENNReal.ofReal
      (bcsExtractionError eps σ k t t t qV qDec qs nY rMin : ℝ) := by
  have he : 0 ≤ (eps : ℝ) := by exact_mod_cast h0
  have hf := a.fs_le
  have hv := a.vc_le
  unfold charge caps bcsExtractionError pqsrError2025_2166
  dsimp only
  push_cast
  simp (disch := positivity) only [ENNReal.ofReal_add,
    ENNReal.ofReal_mul, ENNReal.ofReal_div_of_pos,
    ENNReal.ofReal_pow, ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat,
    ENNReal.ofReal_one]
  gcongr


/-- The worst case uses a supremum over feasible query budgets. No extra
    multiplicative factor is charged for the number of possible splits. -/
theorem charge_sup {eps : ℚ} (h0 : 0 ≤ eps) (σ k t qV qDec qs nY rMin : ℕ) :
    (⨆ a : Allocation t, charge (merkleErrors (2^σ) 21) eps k t qV qDec qs nY rMin a) ≤
      ENNReal.ofReal (bcsExtractionError eps σ k t t t qV qDec qs nY rMin : ℝ) :=
  iSup_le fun a => (charge_mono (merkle_le (by positivity)) _ _ _ _ _ _ _ _ a).trans
    (charge_le h0 _ _ _ _ _ _ _ _ a)

theorem pq128_sup {eps : ℚ} (h0 : 0 ≤ eps) (he : eps ≤ (1 : ℚ) / ((2^266 : ℕ) : ℚ))
    {k t qV qDec qs nY rMin : ℕ} (hk : k ≤ 2^32) (hr : 227 ≤ rMin)
    (ht : t ≤ 2^64) (hV : qV ≤ 2^64) (hDec : qDec ≤ 2^64)
    (hQs : qs ≤ 2^64) (hY : nY ≤ 2^64) :
    (⨆ a : Allocation t, charge (merkleErrors (2^512) 21) eps k t qV qDec qs nY rMin a) ≤
      ENNReal.ofReal (1 / (2^128 : ℝ)) := by
  refine (charge_sup h0 512 k t qV qDec qs nY rMin).trans (ENNReal.ofReal_le_ofReal ?_)
  have h := bcsExtractionError_uniform .shake256_512 hr hk h0 he ht ht ht hV hDec hQs hY
  rw [pqIndiffHashSuite_digestBits_512] at h
  refine le_trans ((Rat.cast_le (K := ℝ)).mpr h) ?_
  norm_num

open Protocol17PrefixAndVfheSecurity

/-- Numerical part of the compiler bound for both layouts. The hypothesis
    that the deployed compiler satisfies the game reduction is separate. -/
theorem profiles (prof : Protocol16BlowupProfile) {K : ℕ} (hK : K ≤ 1024)
    {k t qV qDec qs nY rMin : ℕ} (hk : k ≤ 2^32) (hr : 227 ≤ rMin)
    (ht : t ≤ 2^64) (hV : qV ≤ 2^64) (hDec : qDec ≤ 2^64)
    (hQs : qs ≤ 2^64) (hY : nY ≤ 2^64) :
    (⨆ a : Allocation t, charge (merkleErrors (2^512) 21)
      (prof.pq128RbrError K) k t qV qDec qs nY rMin a) ≤ ENNReal.ofReal (1 / (2^128 : ℝ)) ∧
    (⨆ a : Allocation t, charge (merkleErrors (2^512) 21)
      (protocol17Pq128RbrError prof K) k t qV qDec qs nY rMin a) ≤
      ENNReal.ofReal (1 / (2^128 : ℝ)) := by
  have h16 := prof.pq128RbrError_266 hK
  have h17 := protocol17Pq128RbrError_bounds prof hK
  exact ⟨pq128_sup h16.1 h16.2 hk hr ht hV hDec hQs hY,
    pq128_sup h17.1 h17.2 hk hr ht hV hDec hQs hY⟩

end
end FormalProof4FHE.HasteBoots.HayateMerkle
