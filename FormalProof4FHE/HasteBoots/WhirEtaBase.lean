module
public import FormalProof4FHE.HasteBoots.WhirEtaTransfer
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirEtaBase
open WhirGoldFour (K)
open WhirEtaCounting (initial)
open WhirEtaTransfer WhirEtaAgreement WhirOodBinding
open WhirBooleanRows (decode weight)
open WhirMultiProof (BaseProof GroupProof)
open WhirAuxLinear (combine Cross)
open NativeFields (Goldilocks goldilocksModulus)
open NativeRootMessage (Digest)
open Polynomial Finset
open scoped Classical
noncomputable section

section
variable {F : Type} [Field F] {n D : ℕ}

theorem fixed_coeff (xs ys : Fin n → F) (distinct : Function.Injective xs)
    (s : Finset (Fin n)) (size : D < s.card) (p : F[X]) (deg : p.natDegree ≤ D)
    (agree : ∀ i ∈ s, p.eval (xs i) = ys i)
    (φ : F →+* F) (fixedX : ∀ i, φ (xs i) = xs i) (fixedY : ∀ i, φ (ys i) = ys i) :
    ∀ j, φ (p.coeff j) = p.coeff j := by
  have eq : p.map φ = p := by
    apply WhirIncidence.unique_on xs ys distinct s size (natDegree_map_le.trans deg) deg _ agree
    intro i hi
    rw [eval_map,← fixedX i,eval₂_at_apply,agree i hi,fixedY]
  intro j
  rw [← coeff_map,eq]

theorem fixed_decode (φ : F →+* F) (d : ℕ) (c : ℕ → F) (h : ∀ j, φ (c j) = c j) :
    ∀ j, φ (decode d c j) = decode d c j := by
  induction d generalizing c with
  | zero => exact h
  | succ d ih =>
    intro j
    rw [decode]
    simp only [WhirBooleanRows.join,Pi.add_apply]
    split
    · exact ih c h _
    · rw [map_add,ih _ (fun i => h (2^d+i)),ih c h]

end

def phi := frobenius K goldilocksModulus

theorem generator (w : K) (half : w^(2^16) = -1) : phi w = w := by
  have full : w^(2^17) = 1 := by
    rw [show 2^17 = (2:ℕ)^16*2 by decide,pow_mul,half,neg_one_sq]
  change w^goldilocksModulus = w
  change w^(2^17 * 140737488322560 + 1 : ℕ) = w
  rw [pow_succ,pow_mul,full,one_pow,one_mul]

theorem lift_fixed (x : Goldilocks) : phi (algebraMap Goldilocks K x) = algebraMap Goldilocks K x := by
  change (algebraMap Goldilocks K x)^goldilocksModulus = _
  rw [← map_pow,ZMod.pow_card]

theorem down (x : K) (h : phi x = x) : ∃ a : Goldilocks, algebraMap Goldilocks K a = x := by
  have base := (Subfield.mem_bot_iff_pow_eq_self K goldilocksModulus (x := x)).mpr h
  exact (show (⊥ : Subfield K) ≤ (algebraMap Goldilocks K).fieldRange from bot_le) base

def Base (f : Frame) :=
  (∀ i, phi (f.xs i) = f.xs i) ∧
  ∀ j : Fin 4, ∀ i, phi (f.words j.castSucc i) = f.words j.castSucc i

theorem grouped_base {g : ℕ} (c : Config 15 2 13 106 g) (ctx : Digest)
    (base : Fin 4 → BaseProof 2) (mask : GroupProof 4 2) (w : ℕ → K) (claims : Fin 5 → K) :
    Base (grouped c ctx base mask w claims) := by
  constructor
  · intro i
    simp only [grouped,WhirCosetEvaluation.domain,map_pow,generator c.w c.half]
  · intro j i
    simp only [grouped,WhirMultiProof.rows,Fin.snoc_castSucc]
    exact lift_fixed _

structure Extraction (f : Frame) where
  polys : Witness K
  deg : ∀ j, (polys j).natDegree < 2^15
  many : initial.A ≤ (univ.filter fun i => ∀ j, (polys j).eval (f.xs i) = f.words j i).card
  claims : ∀ j, weight 15 f.weights (polys j) = f.claims j
  base : Fin 4 → ℕ → Goldilocks
  rows : ∀ j i, algebraMap Goldilocks K (base j i) = decode 15 (polys j.castSucc).coeff i
  coeff : ∀ (j : Fin 4) i, ∃ a : Goldilocks, algebraMap Goldilocks K a = (polys j.castSucc).coeff i

theorem extract {f : Frame} (h : Base f) (solved : Solved f) : Nonempty (Extraction f) := by
  obtain ⟨p,dp,many,claims⟩ := solved
  have fix (j : Fin 4) := fixed_coeff f.xs (f.words j.castSucc) f.distinct _
    ((show 2^15-1 < initial.A by decide +kernel).trans_le many)
    (p j.castSucc) (by have := dp j.castSucc; omega)
    (fun _ hi => (mem_filter.mp hi).2 _) phi h.1 (h.2 j)
  choose a ha using fun (j : Fin 4) i => down _ (fixed_decode phi 15 _ (fix j) i)
  exact ⟨⟨p,dp,many,claims,a,ha,fun j i => down _ (fix j i)⟩⟩

variable {f : Frame}

def matrix (d : ℕ) (base : Fin 4 → ℕ → Goldilocks)
    (weights : Fin 4 → ℕ → K) (sent : Fin 4 → Fin 4 → K) : Cross :=
  ⟨fun u s => ∑ j : Fin (2^d), base u j.val • weights s j.val,sent⟩

theorem matrix_opened (d : ℕ) (base : Fin 4 → ℕ → Goldilocks) (p : Witness K)
    (rows : ∀ (u : Fin 4) j, algebraMap Goldilocks K (base u j) = decode d (p u.castSucc).coeff j)
    (w : ℕ → K) (weights : Fin 4 → ℕ → K) (sent : Fin 4 → Fin 4 → K)
    (beta : K) (hw : ∀ i < 2^d, w i = combine (fun s => weights s i) beta)
    (hc : ∀ j : Fin 4, weight d w (p j.castSucc) = combine (sent j) beta) :
    WhirAuxBatch.Opened (matrix d base weights sent) beta := by
  refine ⟨2^d,fun u j => base u j.val,fun s j => weights s j.val,fun _ _ => rfl,?_⟩
  intro u
  change ∑ j : Fin (2^d), base u j.val • combine (fun s => weights s j.val) beta = combine (sent u) beta
  rw [← hc]
  change _ = WhirBooleanRows.dot d (decode d (p u.castSucc).coeff) w
  rw [WhirBooleanRows.dot,← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro j _
  rw [hw _ j.isLt,Algebra.smul_def,rows]

def cross (e : Extraction f) := matrix 15 e.base

theorem opened (e : Extraction f) (weights : Fin 4 → ℕ → K) (sent : Fin 4 → Fin 4 → K)
    (beta : K) (hw : ∀ i < 2^15, f.weights i = combine (fun s => weights s i) beta)
    (hc : ∀ j : Fin 4, f.claims j.castSucc = combine (sent j) beta) :
    WhirAuxBatch.Opened (cross e weights sent) beta := by
  apply matrix_opened 15 e.base e.polys e.rows f.weights weights sent beta hw
  exact fun j => (e.claims j.castSucc).trans (hc j)

theorem checked (h : Base f) (solved : Solved f)
    (weights : Fin 4 → ℕ → K) (sent : Fin 4 → Fin 4 → K)
    (beta : K) (hw : ∀ i < 2^15, f.weights i = combine (fun s => weights s i) beta)
    (hc : ∀ j : Fin 4, f.claims j.castSucc = combine (sent j) beta) :
    ∃ e : Extraction f, (cross e weights sent).checked beta := by
  obtain ⟨e⟩ := extract h solved
  exact ⟨e,WhirAuxBatch.opened_checked (opened e weights sent beta hw hc)⟩

open InputIndexedOracle NativeTranscript MeasureTheory
open WhirPriorScalars (View Request Ready)
open WhirSharedMachine (history shared)
open WhirSharedSumcheck (etaTag)
open WhirMultiProof (Cache mixed)

/-- Inputs determined at the first observation of the shared eta stream. -/
structure Packet where
  ctx : Digest
  base : Fin 4 → BaseProof 2
  mask : GroupProof 4 2
  weights : Fin 4 → ℕ → K
  sent : Fin 4 → Fin 4 → K
  beta : K
  maskClaim : K

def Packet.weight (p : Packet) (j : ℕ) := combine (fun s => p.weights s j) p.beta
def Packet.claims (p : Packet) : Fin 5 → K := Fin.snoc (fun j => combine (p.sent j) p.beta) p.maskClaim

variable {g r : ℕ}

def Packet.frame (p : Packet) (c : Config 15 2 13 106 g) :=
  grouped c p.ctx p.base p.mask p.weight p.claims

theorem Packet.opened (p : Packet) (c : Config 15 2 13 106 g) (h : Solved (p.frame c)) :
    ∃ e : Extraction (p.frame c), WhirAuxBatch.Opened (cross e p.weights p.sent) p.beta := by
  obtain ⟨e⟩ := extract (grouped_base c p.ctx p.base p.mask p.weight p.claims) h
  refine ⟨e,WhirEtaBase.opened e p.weights p.sent p.beta (fun _ _ => rfl) ?_⟩
  intro j
  change p.claims j.castSucc = _
  rw [Packet.claims,Fin.snoc_castSucc]

theorem authenticated {S R : Type} (step : S → OracleMachine.Command S R) (start : S) (q : ℕ)
    (profile : Digest) (plan : Fin r → Request)
    (packet : Input → Cache → View r → Packet) (cfg : Auxiliary S R q g)
    (slots : Fin 8 → WhirAuthenticatedChain.Slot S R) (hq : q ≤ 2^128)
    (threshold : initial.A ≤ cfg.first.cert.A) :
    ∃ exc : Set World, law exc ≤
        ((q : ENNReal) * (1 / 2^168 + 1 / 2^381) + ((q+1 : ℕ) : ENNReal) * (1 / 2^128))
          + (q : ENNReal) * (1 / 2^170) ∧
      ∀ u ∉ exc, WhirAuthenticatedChain.All step start q slots u ∧
        ∀ pre post z, WhirGamma.completed profile etaTag pre post z (shared u) (history step q start u).2 →
        ∀ v, Ready profile pre plan u v →
          let p := packet pre (WhirStoppedCache.frozenCache step start q
            (WhirRowSearch.streamKey profile etaTag pre) u) v
          ∀ state : WhirSharedSumcheck.State K, state.size = 2^15 →
            state.weight = p.weight → state.sigma = combine p.claims z →
            Chain step start q cfg u ⟨cfg.first.src (mixed p.base p.mask p.ctx z),state⟩ →
            ∃ e : Extraction (p.frame cfg.first.toConfig),
              WhirAuxBatch.Opened (cross e p.weights p.sent) p.beta := by
  obtain ⟨exc,sz,h⟩ := sound step start q profile plan
    (fun pre old v => (packet pre old v).frame cfg.first.toConfig) cfg slots hq
  refine ⟨exc,sz,?_⟩
  intro u out
  obtain ⟨auth,ok⟩ := h u out
  refine ⟨auth,?_⟩
  intro pre post z done v ready p state size w sigma chainOK
  exact p.opened _ (ok pre post z done v ready _
    (grouped_link cfg.first.toConfig p.ctx p.base p.mask p.weight p.claims z threshold
      state size w sigma) chainOK)

end
end FormalProof4FHE.HasteBoots.WhirEtaBase
