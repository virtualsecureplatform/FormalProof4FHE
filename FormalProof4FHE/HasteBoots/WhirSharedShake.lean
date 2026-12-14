module
public import FormalProof4FHE.HasteBoots.WhirNonceSearch
import all Init.Data.String.Defs

@[expose] public section

namespace FormalProof4FHE.HasteBoots.WhirSharedShake
open WhirJointQueries WhirMachinePrefixes InputIndexedOracle NativeTranscript
open MeasureTheory

noncomputable section

/-- Reserve offsets 0..63 at 51-byte inputs for the grinding digest.
The auxiliary independent coordinates fill all other unused positions.
This is a distributional argument for this phase only. -/
def shift : Coordinate → Coordinate
  | .inl (x,j) => .inl (x, if x.length = 51 then j+64 else j)
  | .inr (x,j) => if x.length = 51 then .inl (x,j.val) else .inr (x,j)

theorem shift_inj : Function.Injective shift := by
  rintro (⟨x,i⟩|⟨x,i⟩) (⟨y,j⟩|⟨y,j⟩) h <;>
    simp only [shift] at h <;> split_ifs at h <;>
    simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at h <;>
    (obtain ⟨rfl,h⟩ := h; simp; omega)

def lift (w : World) : World := fun c => w (shift c)

theorem lift_measurable : Measurable lift :=
  Measurable.of_eval fun c => measurable_pi_apply (shift c)

theorem lift_law : law.map lift = law := by
  unfold law lift
  rw [Measure.map_infinitePi_infinitePi_of_inj shift_inj]

theorem short (s : Seed) (length : s.1.length = 32) (a : Nonce) :
    (powInput s a).length = 51 := by
  have tag : (utf8 "WHIR-POW-v2").length = 11 := by decide +kernel
  simp [powInput, tag, length, TranscriptFrame.littleEndian_length]

theorem long (s : Seed) (a : Nonce) (t : ℕ) :
    51 < (queryInput s a t).length := by
  have label : (utf8 "WHIR coset queries v1").length = 21 := by decide +kernel
  simp only [queryInput, requestInput, afterNonce, appendBytes, absorb, List.length_append,
    TranscriptFrame.encode_length, TranscriptFrame.littleEndian_length, label]
  omega

theorem new_long (p : Input) (profile : Fin 64 → Byte) :
    51 < (new p profile).input.length := by
  simp only [new, absorb, List.length_append, TranscriptFrame.encode_length, List.length_ofFn]
  omega

theorem seed_same (tr : Transcript) (len : 51 < tr.input.length) (w : World) :
    (seedPhase tr (lift w)).run.1 = (seedPhase tr w).run.1 := by
  have h : (requestInput tr (utf8 "WHIR PoW seed v1") 32).length ≠ 51 := by
    simp only [requestInput, absorb, List.length_append]
    omega
  have eq : bytes (lift w) (requestInput tr (utf8 "WHIR PoW seed v1") 32) 0 32 =
      bytes w (requestInput tr (utf8 "WHIR PoW seed v1") 32) 0 32 := by
    simp [bytes, block, shake, lift, shift, h]
  change (bytes (lift w) (requestInput tr _ _) 0 32,
    absorb (absorb tr 2 _ _) 3 _ (bytes (lift w) (requestInput tr _ _) 0 32)) = _
  rw [eq]
  rfl

theorem positions_same (s : Seed) (a : Nonce) (bits t : ℕ) (w : World) :
    positions s a bits t (lift w) = positions s a bits t w := by
  rw [positions_eq,positions_eq]
  have eq : raw (observe (powInput s a) (queryInput s a t) t (lift w)) =
      raw (observe (powInput s a) (queryInput s a t) t w) := by
    funext i
    simp [raw, observe, coord, lift, shift, ne_of_gt (long s a t)]
  rw [eq]

theorem digest_same (s : Seed) (length : s.1.length = 32) (a : Nonce) (w : World) :
    sha512 (lift w) (powInput s a) = block w (powInput s a) 0 64 := by
  funext j
  simp [sha512, lift, shift, short s length a, block, shake]

theorem transport (event : Set World) :
    law (lift ⁻¹' event) ≤ law event := by
  simpa only [lift_law] using Measure.le_map_apply (μ := law) lift_measurable.aemeasurable event

variable {bits : ℕ}

/-- The benchmark's SHAKE256-512 suite uses the same XOF for all three
inputs. No independent hash primitive is invoked in this event. -/
theorem shared_trial (tr : Transcript) (len : 51 < tr.input.length)
    (nonce : Seed → Nonce) (t cut : ℕ) (fits : bits ≤ 64)
    (allowed : Seed → Finset (Fin (2^bits))) (n : ℕ)
    (cap : ∀ s, (allowed s).card ≤ n) :
    law {w | let s := (seedPhase tr w).run.1
             powPass cut (block w (powInput s (nonce s)) 0 64) ∧
             ∀ j ∈ positions s (nonce s) bits t w, j ∈ (allowed s).image Fin.val} ≤
      ENNReal.ofReal (budget cut t bits n : ℝ) := by
  refine (measure_mono ?_).trans ((transport _).trans (trial tr nonce t cut fits allowed n cap))
  intro w hw
  have hs : (seedPhase tr w).run.1.1.length = 32 := challenge_length _ _ _ _
  simpa only [Set.mem_preimage, Set.mem_ofPred_eq, seed_same tr len w,
    positions_same, digest_same _ hs] using hw

theorem shared_far_trial {N lanes : ℕ} (pos : 0 < lanes)
    (layout : Fin (2^bits) × Fin lanes ≃ Fin N) (agree : Finset (Fin N))
    (agr : ℚ) (far : (agree.card : ℚ) / N ≤ agr)
    (tr : Transcript) (len : 51 < tr.input.length)
    (nonce : Seed → Nonce) (t : ℕ) (fits : bits ≤ 64)
    (b : ℕ) (grinding : b = 17 ∨ b = 18) :
    law {w | let s := (seedPhase tr w).run.1
             powPass (2^(24-b)) (block w (powInput s (nonce s)) 0 64) ∧
             ∀ j ∈ (positions s (nonce s) bits t w).mergeSort.dedup,
               j ∈ (whole lanes layout agree).image Fin.val} ≤
      ENNReal.ofReal ((agr^t / ((2^b : ℕ) : ℚ) : ℚ) : ℝ) := by
  refine (measure_mono ?_).trans ((transport _).trans
    (far_trial pos layout agree agr far tr nonce t fits b grinding))
  intro w hw
  have hs : (seedPhase tr w).run.1.1.length = 32 := challenge_length _ _ _ _
  simpa only [Set.mem_preimage, Set.mem_ofPred_eq, seed_same tr len w,
    positions_same, digest_same _ hs] using hw


open WhirNonceSearch
variable {S : Type} (step : S → OracleMachine.Command S Bool)
    (s : Seed) (t : ℕ) (start : S)

def shared (length : s.1.length = 32) : Routing s t where
  map := shift
  inj := shift_inj
  separate := by
    intro a b i j eq
    have ne (u v : Nonce) : powInput s u ≠ queryInput s v t := by
      intro h
      have he := congrArg List.length h
      have := long s v t
      rw [short s length u] at he
      omega
    cases i <;> cases j <;>
      simp only [request, coord, shift, short s length, ite_true, key, Sum.inl.injEq] at eq
    · exact pow_inj s eq
    · exact (ne a b eq).elim
    · exact (ne b a eq.symm).elim
    · exact query_inj s t eq

/-- Adaptive search, with real requests to a single ideal XOF. The prefix
may include partial reads of a queried block before the grinding digest. -/
theorem shared_far_search (length : s.1.length = 32) {N lanes : ℕ} (pos : 0 < lanes)
    (layout : Fin (2^bits) × Fin lanes ≃ Fin N) (agree : Finset (Fin N))
    (agr : ℚ) (far : (agree.card : ℚ) / N ≤ agr)
    (q b : ℕ) (fits : bits ≤ 64) (grinding : b = 17 ∨ b = 18)
    (out : Log (S ⊕ Bool) → Nonce) :
    law {w | let a := out (past step start q w).run
             powPass (2^(24-b)) (block w (powInput s a) 0 64) ∧
             ∀ j ∈ (positions s a bits t w).mergeSort.dedup,
               j ∈ (whole lanes layout agree).image Fin.val} ≤
      ((q+1 : ℕ) : ENNReal) * ENNReal.ofReal ((agr^t / ((2^b : ℕ) : ℚ) : ℚ) : ℝ) := by
  simp only [unique_iff]
  refine (measure_mono ?_).trans ((search step s t (shared s t length) start q (2^(24-b)) fits out
    (fun _ => whole lanes layout agree) _ (fun _ => le_rfl)).trans ?_)
  · rintro w ⟨hp,hq⟩
    rw [← digest_same s length] at hp
    rw [← positions_same s _ _ _ w, positions_eq] at hq
    refine ⟨hp,?_⟩
    intro i
    have mem := hq _ (List.mem_map.mpr ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,rfl⟩)
    obtain ⟨a,ha,he⟩ := Finset.mem_image.mp mem
    exact (Fin.ext he : a = _) ▸ ha
  · apply mul_le_mul_of_nonneg_left _ bot_le
    apply WhirRomSecurity.ofReal_rat_le_of_le
    unfold budget
    have eq : ((2^(24-b) : ℕ) : ℚ) / 256^3 = 1 / ((2^b : ℕ) : ℚ) := by
      rcases grinding with rfl | rfl <;> norm_num
    rw [eq, one_div, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      ((whole_fraction pos layout agree).trans far) _) (by positivity)

end
end FormalProof4FHE.HasteBoots.WhirSharedShake
