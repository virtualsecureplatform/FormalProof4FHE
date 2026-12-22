module
public import FormalProof4FHE.TFHE.PBSQuarterMixTable
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.PostRank
open Double Triple.Dormant Transcript Harmonic
open TwoWeights (tuned)
open scoped Classical
open Sparse (issued)
set_option exponentiation.threshold 20000

section Tape
variable (k : Response.Fixed) (t : Twiddles) (f : Hybrid.Registers) (bs : List Op)
local notation "σ" => secret (Prod.fst k)
local notation "R" => Prod.fst (Prod.snd k)
local notation "T" => Prod.snd (Prod.snd k)
local notation "OK" => Greedy.cool σ t T R
local notation "op" => ((0, 0) : Op)
local notation "G" => bs.length
local notation "J" => issued t k f bs

def lowStop {v : ℕ} (cs : Fin v → Cipher) : Prop :=
  (Greedy.short cs ∨ Letters.event cs (ParityWalk.menu v (ParityWalk.cutoff v))) ∨
    OrderBand.found cs

theorem both (hn : G ≤ 2 ^ 40) (hg : 5325 ≤ G) (hl : Fiber.linked bs.reverse)
    (hb : ∀ o ∈ bs, o = op) :
    (𝔼 u, flag (lowStop (J u))) ≤
      flag (¬ OK) + (1 / 2 ^ 39 + 1 / 2 ^ 45 + 10 / 2 ^ 56) := by
  by_cases h : OK
  · have hu := ParityWalk.both k t f bs hn hg hl hb
    rw [flag_false (not_not.mpr h), zero_add] at hu ⊢
    refine le_trans ?_ (add_le_add hu (OrderBand.batch k t f bs h hb))
    rw [← Finset.expect_add_distrib]
    exact Finset.expect_le_expect fun _ _ => flag_union id
  rw [flag_true h]
  refine Finset.expect_le Finset.univ_nonempty fun _ _ => ?_
  unfold flag
  split <;> norm_num
end Tape

section Bounds
variable {n : ℕ} (rows : RowLaws stock) (bits : Fin (n + 1) → Bool) (t : Twiddles) (os : List Op)
local notation "G" => os.length
local notation "op" => ((0, 0) : Op)
local notation "L" => os.reverse

def stop {v : ℕ} (cs : Fin v → Cipher) : Prop :=
  ParityWalk.lost cs ∨ OrderBand.found cs

def remains {v : ℕ} (cs : Fin v → Cipher) : Prop :=
  ¬ stop cs ∧ TwoWeights.heavy tuned cs

def prepaid := Hybrid.mean rows fun a : Hybrid.Base n =>
  let C := issued t a.1 (Hybrid.input bits a) L
  𝔼 u, flag (lowStop (C u))

theorem tape (hn : G ≤ 2 ^ 40) (hg : 5325 ≤ G)
    (hl : Fiber.linked os) (hb : ∀ o ∈ os, o = op) :
    prepaid rows bits t os ≤ 230 / 2 ^ 40 + 1 / 2 ^ 45 + 10 / 2 ^ 56 := by
  have hh := Hybrid.mean_le rows (fun a : Hybrid.Base n =>
    both a.1 t (Hybrid.input bits a) L (by simpa) (by simpa) (by simpa)
      (fun o h => hb o (List.mem_reverse.mp h)))
  rw [Hybrid.mean_add, Logged.normalized] at hh
  have he := Sparse.fixed (n := n) rows
    (fun s R r => flag (¬ Greedy.cool (secret s) t r R)) (fun s r => Greedy.bad (secret s) t r)
  exact hh.trans ((add_le_add he le_rfl).trans (by norm_num))

def risk := Hybrid.mean rows fun a : Hybrid.Base n =>
  let C := issued t a.1 (Hybrid.input bits a) L
  𝔼 u, flag (remains (C u))

theorem charge {v : ℕ} (cs : Fin v → Cipher) (h : TwoWeights.heavy tuned cs) :
    (lowStop cs ∨ Sparse.small cs 72) ∨ remains cs := by
  by_cases hs : stop cs
  · rcases hs with hl | hf
    · rcases hl with hsh | hed
      · exact .inl (.inl (.inl (.inl hsh)))
      · rcases ParityWalk.restrict cs _ hed with hsm | hev
        · exact .inl (.inr hsm)
        · exact .inl (.inl (.inl (.inr hev)))
    · exact .inl (.inl (.inr hf))
  · exact .inr ⟨hs, h⟩

theorem account :
    TwoWeights.risk tuned rows bits t os ≤
      prepaid rows bits t os + Sparse.risk rows bits t os 72 + risk rows bits t os := by
  unfold TwoWeights.risk prepaid Sparse.risk risk
  rw [← Hybrid.mean_add, ← Hybrid.mean_add]
  refine Hybrid.mean_le rows fun _ => ?_
  rw [← Finset.expect_add_distrib, ← Finset.expect_add_distrib]
  exact Finset.expect_le_expect fun _ _ => (flag_union (charge _)).trans
    (add_le_add (flag_union id) le_rfl)

theorem improves_openRisk :
    risk rows bits t os ≤ ParityWalk.openRisk rows bits t os :=
  Hybrid.mean_le rows fun _ => Finset.expect_le_expect fun _ _ =>
    monoFlag fun h => ⟨fun hl => h.1 (.inl hl), TwoWeights.stronger tuned _ h.2⟩

theorem levelSeven_le :
    LevelSeven.risk rows bits t os ≤ risk rows bits t os := by
  refine Hybrid.mean_le rows fun a => Finset.expect_le_expect fun u _ => monoFlag fun h => ?_
  let cs := issued t a.1 (Hybrid.input bits a) L u
  have hob : OrderBand.remains cs := LevelSeven.remains_orderBand cs h
  refine ⟨fun hs => ?_, ?_⟩
  · rcases hs with hl | hf
    · exact hob.2.1 hl
    · exact hob.1 (.inr hf)
  · have hsub : LevelSix.finer cs ⊆ TwoWeights.unpaid tuned cs := Finset.filter_subset _ _
    exact lt_of_lt_of_le hob.2.2 (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun b _ _ => inv_nonneg.mpr (Quarter.scale_pos b).le))

theorem distance_small (hn : G ≤ 2 ^ 40) :
    (1 / 2 ^ 5516 : ℝ) + G * (1 / 2 ^ 313) ≤ 1 / 2 ^ 272 := by
  have h1 : (1 / 2 ^ 5516 : ℝ) ≤ 1 / 2 ^ 273 :=
    one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by decide : 273 ≤ 5516))
  have hG : (G : ℝ) ≤ 2 ^ 40 := by exact_mod_cast hn
  have h2 : (G : ℝ) * (1 / 2 ^ 313) ≤ 1 / 2 ^ 273 :=
    (mul_le_mul_of_nonneg_right hG (by positivity)).trans (by norm_num)
  linarith only [h1, h2]

theorem linked (d : ℕ) {p q : ℕ} (Hq : Hybrid.Budget d p q)
    (hg : 5325 ≤ G) (hn : G ≤ 2 ^ 40) (hl : Fiber.linked os) (hb : ∀ o ∈ os, o = op) :
    (stockLaw rows (n + 1)).real (Set.ofPred (Tilt.failure bits t d os)) ≤
      risk rows bits t os + G * (1 / 2 ^ p) + 231 / 2 ^ 40 := by
  have hd72 := (Distance.base72 rows bits t os hl hn).trans (distance_small os hn)
  linarith only [TwoWeights.arbitrary tuned rows bits t os d Hq,
    account rows bits t os, tape rows bits t os hn hg hl hb, hd72]

theorem probability (d : ℕ) {p q : ℕ} (Hq : Hybrid.Budget d p q)
    (g : ℕ) (hg : 5325 ≤ g) (hn : g ≤ 2 ^ 40) :
    (stockLaw rows (n + 1)).real (Set.ofPred (Tilt.failure bits t d (chain g))) ≤
      risk rows bits t (chain g) + g * (1 / 2 ^ p) + 231 / 2 ^ 40 := by
  have hh := linked rows bits t (chain g) d Hq (by simpa [chain]) (by simpa [chain])
    (Fiber.self_linked g) (fun _ ho => (List.mem_replicate.mp ho).2)
  rwa [show (chain g).length = g by simp [chain]] at hh

def fits (g d : ℕ) := 5328 ≤ g → risk rows bits t (chain g) ≤
  g * (if d ≤ 69 then 61 / 2 ^ 46 else 45 / 2 ^ 46)

theorem certified (d : ℕ) (hd : 42 ≤ d) (hu : d ≤ 72)
    (g : ℕ) (hn : g ≤ 2 ^ 40) (ha : fits rows bits t g d) :
    (stockLaw rows (n + 1)).real (Set.ofPred (Tilt.failure bits t d (chain g))) ≤
      g * (1 / 2 ^ 40) := by
  by_cases h : g ≤ 5327
  · have hh := Taper.per82 bits rows t (chain g) (Fiber.self_linked g) (by simpa [chain])
    rw [show (chain g).length = g by simp [chain]] at hh
    exact (measureReal_mono (Margin.shrink bits t hd (by omega : d ≤ 82) (chain g))).trans hh
  have hg : 5328 ≤ g := by omega
  have he : (5328 : ℝ) ≤ g := by exact_mod_cast hg
  have hh := ha hg
  by_cases hz : d ≤ 69
  · rw [ite_eq_left hz] at hh
    refine (measureReal_mono (Margin.shrink bits t hd hz (chain g))).trans
      ((probability rows bits t 69 Hybrid.budget69 g (by omega) hn).trans ?_)
    linarith only [he, hh]
  rw [ite_eq_right hz] at hh
  refine (measureReal_mono (Margin.shrink bits t hd hu (chain g))).trans
    ((probability rows bits t 72 Hybrid.budget72 g (by omega) hn).trans ?_)
  linarith only [he, hh]
end Bounds

section Orders
variable {n d : ℕ} (cs : Fin n → Cipher) (q : Tuple n)

theorem pow_two_val {m : ℕ} (hm : m < 16) : ((2 : Z) ^ m).val = 2 ^ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ, Fin.val_mul, ih (by omega), show (2 : Z).val = 2 from rfl, ← pow_succ]
    exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) hm)

theorem top_order_ne_zero (hd1 : 1 ≤ d) (hd16 : d ≤ 16)
    (hnot : ¬ Quarter.grid (d - 1) q) :
    (fun j => (2 : Z) ^ (d - 1) * q j) ≠ 0 := by
  intro heq
  apply hnot
  intro j
  have hj : (2 : Z) ^ (d - 1) * q j = 0 := congrFun heq j
  have hval : ((2 : Z) ^ (d - 1) * q j).val = 0 := congrArg Fin.val hj
  rw [Fin.val_mul, pow_two_val (by omega : d - 1 < 16)] at hval
  have hdvd : 65536 ∣ 2 ^ (d - 1) * (q j).val := Nat.dvd_of_mod_eq_zero hval
  have hpow : 2 ^ (d - 1) * 2 ^ (16 - (d - 1)) = 65536 := by
    rw [← pow_add, show d - 1 + (16 - (d - 1)) = 16 by omega]
    rfl
  have hdvd' : 2 ^ (d - 1) * 2 ^ (16 - (d - 1)) ∣ 2 ^ (d - 1) * (q j).val :=
    Nat.dvd_trans (dvd_of_eq hpow) hdvd
  exact (Nat.mul_dvd_mul_iff_left (by positivity : 0 < 2 ^ (d - 1))).mp hdvd'

theorem top_order_support (h : remains cs) (hd1 : 1 ≤ d) (hd16 : d ≤ 16)
    (hq : q ∈ Harmonic.residual (requests cs)) (hnot : ¬ Quarter.grid (d - 1) q) :
    ParityWalk.cutoff n < (Sparse.supp (fun j => (2 : Z) ^ (d - 1) * q j)).card :=
  ParityWalk.separated cs q (fun hl => h.1 (.inl hl)) ((2 : Z) ^ (d - 1)) hq
    (top_order_ne_zero q hd1 hd16 hnot)

theorem top_order_medium (h : remains cs) (hn : n ≤ 8019) (hd1 : 1 ≤ d) (hd16 : d ≤ 16)
    (hq : q ∈ Harmonic.residual (requests cs)) (hnot : ¬ Quarter.grid (d - 1) q) :
    1106 ≤ (Sparse.supp (fun j => (2 : Z) ^ (d - 1) * q j)).card := by
  have hh := top_order_support cs q h hd1 hd16 hq hnot
  unfold ParityWalk.cutoff at hh
  split at hh <;> omega

theorem top_order_long (h : remains cs) (hd1 : 1 ≤ d) (hd16 : d ≤ 16)
    (hq : q ∈ Harmonic.residual (requests cs)) (hnot : ¬ Quarter.grid (d - 1) q) :
    136 ≤ (Sparse.supp (fun j => (2 : Z) ^ (d - 1) * q j)).card := by
  have hh := top_order_support cs q h hd1 hd16 hq hnot
  unfold ParityWalk.cutoff at hh
  split at hh
  · omega
  · split at hh <;> omega

theorem all10 (h : remains cs) (hd : 7 ≤ d) (hi : d ≤ 16)
    (hunpaid : q ∈ TwoWeights.unpaid tuned cs) (hg : Quarter.grid d q)
    (hn : n ≤ QuarterMix.limit10 d) :
    (OrderBand.orders q d).card < d :=
  QuarterMix.all10_unpaid cs q (fun hs => h.1 (.inl (.inl hs))) (fun hf => h.1 (.inr hf))
    hd hi hunpaid hg hn

theorem all19 (h : remains cs) (hd : 7 ≤ d) (hi : d ≤ 16)
    (hunpaid : q ∈ TwoWeights.unpaid tuned cs) (hg : Quarter.grid d q)
    (hn : n ≤ QuarterMix.limit19 d) :
    (QuarterMix.orders19 q d).card < d :=
  QuarterMix.all19_unpaid cs q (fun hs => h.1 (.inl (.inl hs))) (fun hf => h.1 (.inr hf))
    hd hi hunpaid hg hn

end Orders
end Circuit.PostRank
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
