import FormalProof4FHE.LWE.GSWOneCircularIntervalCoverReusable

/-! # Reusing one generated GSW key for arbitrary stored NAND circuits -/

open Matrix OracleComp Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical

namespace FormalProof4FHE.LWE.GSWOneCircular.Operational

open GSWGadget GSWBootstrap GSWAccumulator GSWPublicKey GSWCircuit GSWSampling
open RecursiveQuadraticParameters GSWQuadraticPreimageParameters

/-! ## The native key law at the factored modulus used for bootstrapping -/

section

variable {m n d p : ℕ}

/-- Express a sampler at an equal modulus, without adding any coins. -/
def noise (h : m = n) (χ : ProbComp (ZMod m)) : ProbComp (ZMod n) := h ▸ χ

def gadget (h : m = n) (α : Parameters m) : Parameters n := h ▸ α

theorem gadget_eq (h : m = n) (α : Parameters m) (β : Parameters n)
    (hb : α.base = β.base) (hl : α.levels = β.levels) : gadget h α = β := by
  subst n
  cases α
  cases β
  simp only at hb hl
  subst_vars
  rfl

/-- The stored matrices and secret bits are transported together. -/
def key {α : Parameters m} {β : Parameters n} (h : m = n) (hg : gadget h α = β)
    (K : KeyMaterial α d p) : KeyMaterial β d p := by
  subst n
  subst β
  exact K

theorem key_law [NeZero m] [NeZero n] {α : Parameters m} {β : Parameters n}
    (h : m = n) (hg : gadget h α = β) (χ : ProbComp (ZMod m)) (d p : ℕ) :
    key h hg <$> generateKeys α d p χ = generateKeys β d p (noise h χ) := by
  subst n
  subst β
  exact id_map _

theorem bounds [NeZero m] [NeZero n] (h : m = n) (χ : ProbComp (ZMod m)) {b : ℕ}
    (hb : ∀ e ∈ support χ, (LatticeCrypto.centeredRepr e).natAbs ≤ b) :
    ∀ e ∈ support (noise h χ), (LatticeCrypto.centeredRepr e).natAbs ≤ b := by
  subst n
  exact hb

variable (k : ℕ) (hc : lookupExponent k ≤ scale k ^ 2)

include hc in
theorem same : modulus k = factor k * lookupModulus k :=
  (RecursiveFeatureBootstrapParameters.factor_mul_lookup k hc).symm

theorem same_gadget :
    gadget (same k hc) (native k) = GSWQuadraticPreimageParameters.params k hc :=
  gadget_eq _ _ _ rfl rfl

end

/-! ## Correctness for all wires at the circular security parameters -/

section

variable (k : ℕ) (P : Polynomial ℕ)
local notation "N" => dimension k
local notation "M" => publicSamples k
local notation "B" => keyBound P k
local notation "O" => outputBound P k

variable (h : lookupModulus k * postNandBound P k < modulus k)
local notation "cap" => capacity_of_budget P k h
local notation "G" => GSWQuadraticPreimageParameters.params k cap
local notation "lev" => GSWQuadraticPreimageParameters.level k cap
local notation "bit" => GSWQuadraticPreimageParameters.oneCode k
local notation "ct" => StoredCiphertext G (N+1)

theorem public_budget : M * B ≤ O := by
  have hp := Nat.mul_le_mul_left (1 + P.eval k) (publicEncryptionBound_le_outputBound 0 k)
  simp only [outputBound,keyBound,Polynomial.eval_zero,add_zero,one_mul] at hp
  simpa only [outputBound,keyBound,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hp

theorem evaluate_correct {a w : ℕ} (s : Fin N → Bool)
    (controls : Vector ct N) (initial : Vector ct a) (messages : Vector Bool a)
    (program : Program a w) (output : Fin w)
    (hc : ∀ i, NoiseBound G (GSWOperations.extendedSecret (GSWSelfKey.binaryEmbed s))
      (ciphertextView G (controls.get i)) (bitMessage (s i)) B)
    (hi : ∀ i, NoiseBound G (GSWOperations.extendedSecret (GSWSelfKey.binaryEmbed s))
      (ciphertextView G (initial.get i)) (bitMessage (messages.get i)) O) :
    decrypt G (GSWSelfKey.binaryEmbed s)
      (ciphertextView G (evaluate G lev bit controls initial program output)) lev =
      (runBits messages program).get output := by
  apply decrypt_eq_bit _ _ _ _ O
  · apply runStored_rel (refreshedNand G lev bit controls)
      (fun x b ↦ NoiseBound G (GSWOperations.extendedSecret (GSWSelfKey.binaryEmbed s))
        (ciphertextView G x) (bitMessage b) O) initial messages program _ hi
    intro x y b d hx hy
    exact noiseBound_refreshedNand P k h s _ _
      (fun i ↦ ciphertextView G (controls.get i)) b d hc hx hy
  rw [RecursiveFeatureBootstrapParameters.gadget_distance]
  exact output_margin P k h

end

/-! ## One generated key suffices for arbitrary shared circuits -/

section

variable (k : ℕ) (P : Polynomial ℕ)
local notation "N" => dimension k
local notation "M" => publicSamples k
local notation "Q" => factor k * lookupModulus k
local notation "B" => keyBound P k

variable (h : lookupModulus k * postNandBound P k < modulus k)
local notation "cap" => capacity_of_budget P k h
local notation "G" => GSWQuadraticPreimageParameters.params k cap
local notation "lev" => GSWQuadraticPreimageParameters.level k cap
local notation "bit" => GSWQuadraticPreimageParameters.oneCode k

/-- A single key works for all DAGs, plaintexts, selectors and output wires. -/
def Valid {m n p : ℕ} [NeZero m] [NeZero n] {r : ℕ}
    (α : Parameters (m*n)) (l : Fin α.levels) (one : ZMod n)
    (z : KeyMaterial α r p) :=
  ∀ {a w : ℕ} (coins : Vector (SelectorCoins p ((r+1)*α.levels)) a)
    (messages : Vector Bool a) (program : Program a w) (output : Fin w),
    decrypt α (GSWSelfKey.binaryEmbed z.secretBits)
      (ciphertextView α (evaluate α l one z.controls
        (encryptInputsStored α z.publicKey coins messages) program output)) l =
      (runBits messages program).get output

theorem good (draws : KeyDraws G N M) (hg : GoodDraws G B draws) :
    Valid G lev bit (materialFromDraws G draws) := by
  intro a w coins messages program output
  apply evaluate_correct k P h draws.seed.1 _ _ messages program output
  · intro i
    simpa only [materialFromDraws,storedFreshBootKey,Vector.get_ofFn,
      ciphertextView_storeCiphertext,freshBootKey] using
        noiseBound_fresh G (GSWSelfKey.binaryEmbed draws.seed.1)
          (draws.seed.1 i) (draws.seed.2.2 i) (controlErrors G draws i) B (fun _ ↦ hg _)
  intro i
  have hp := noiseBound_encryptStored G (GSWSelfKey.binaryEmbed draws.seed.1)
    (materialFromDraws G draws).publicKey (coins.get i) (messages.get i) B
    (fun sample ↦ by
      simp only [materialFromDraws,freshPublicKey_phase]
      exact hg _)
  simp only [encryptInputsStored,Vector.get_ofFn]
  exact fun column ↦ (hp column).trans (public_budget k P)

theorem all_keys (χ : ProbComp (ZMod (Q)))
    (hχ : ∀ e ∈ support χ, (LatticeCrypto.centeredRepr e).natAbs ≤ B) :
    Pr[Valid G lev bit | generateKeys G N M χ] = 1 := by
  have h₀ : Pr[GoodDraws G B | sampleKeyDraws G N M χ] = 1 := by
    rw [probEvent_goodDraws,probEvent_eq_one_iff.mpr ⟨by simp,hχ⟩,one_pow]
  rw [generateKeys,probEvent_map]
  exact le_antisymm probEvent_le_one (h₀ ▸ probEvent_mono (fun x _ ↦ good k P h x))

end

/-! ## Exact operational correctness under both fresh noise laws -/

section

theorem experiment {m n d p a w : ℕ} [NeZero m] [NeZero n]
    (α : Parameters (m*n)) (l : Fin α.levels) (one : ZMod n)
    (χ : ProbComp (ZMod (m*n))) (hv : Pr[Valid α l one | generateKeys α d p χ] = 1)
    (messages : Vector Bool a) (program : Program a w) (output : Fin w) :
    Pr[= true | correctnessExperiment (dimension := d) (samples := p)
      α l one χ messages program output] = 1 := by
  rw [← probEvent_eq_eq_probOutput,probEvent_eq_one_iff]
  refine ⟨by simp,?_⟩
  intro b hb
  simp only [correctnessExperiment,support_bind,Set.mem_iUnion,encryptInputs,
    support_map,Set.mem_image,support_pure,Set.mem_singleton_iff] at hb
  obtain ⟨z,hz,_,⟨coins,_,rfl⟩,rfl⟩ := hb
  exact decide_eq_true ((probEvent_eq_one_iff.mp hv).2 z hz coins messages program output)

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => publicSamples k
local notation "R" => ZMod (modulus k)
local notation "G" hc:arg => GSWQuadraticPreimageParameters.params k hc
local notation "lev" hc:arg => GSWQuadraticPreimageParameters.level k hc
local notation "bit" => GSWQuadraticPreimageParameters.oneCode k

/-- The same generator as in the security game works for every circuit,
and the public encryption and evaluation experiment always returns true. -/
def Correct (χ : ProbComp R) :=
  ∃ hc : lookupExponent k ≤ scale k ^ 2,
    Pr[fun z ↦ Valid (G hc) (lev hc) bit (key (same k hc) (same_gadget k hc) z) |
      generateKeys (native k) N M χ] = 1 ∧
    ∀ {a w : ℕ} (messages : Vector Bool a) (program : Program a w) (output : Fin w),
      Pr[= true | correctnessExperiment (dimension := N) (samples := M)
        (G hc) (lev hc) bit (noise (same k hc) χ) messages program output] = 1

theorem correct (P : Polynomial ℕ) (h : lookupModulus k * postNandBound P k < modulus k)
    (χ : ProbComp R) (hb : ∀ e ∈ support χ,
      (LatticeCrypto.centeredRepr e).natAbs ≤ keyBound P k) : Correct k χ := by
  let hc := capacity_of_budget P k h
  have hv := all_keys k P h _ (bounds (same k hc) χ hb)
  refine ⟨hc,?_,fun messages program output ↦ experiment _ _ _ _ hv messages program output⟩
  rw [← probEvent_map, key_law]
  exact hv

theorem native_correct : ∀ᶠ i in atTop, Correct i (fresh i) := by
  filter_upwards [eventually_wide_budget] with i hi
  apply correct i (multiplier i) hi
  rw [keyBound_eq]
  exact fresh_bound i

theorem interval_correct : ∀ᶠ i in atTop, Correct i (IntervalCover.noise i) := by
  filter_upwards [IntervalCover.eventually_ready] with i hi
  exact correct i _ (IntervalCover.budget_ok hi) _ (IntervalCover.noise_bound hi)

end

end FormalProof4FHE.LWE.GSWOneCircular.Operational
