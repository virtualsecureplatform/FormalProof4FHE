import FormalProof4FHE.LWE.GSWOneCircularSwitchPairs

/-! # Reading the tagged table at fixed encryption secret -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Separate.Cube.Adaptive.Threshold.Edges.Flux.Hadamard.Tagged.Reindexed
open Restriction GSWSelfKey GSWSampling Prediction Extrapolate Interaction Ball Ball.Many Pairs

variable {n h m q d : ℕ} [NeZero q] (C : Family n h m)
  (g : GSWGadget.Parameters q) (p : ℕ)
local notation "M" => errorCount g n p
local notation "Body" => Fin M → ZMod q

def free (x : Bits n) := (∀ a, x (C.pos a) = false) ∧
  ∀ i a, x (C.slot i a) = false

theorem unchanged (s r x : Bits n) (hx : free C x) :
    phase g p (shared C g p s) (Parity.combine r x) =
      phase g p (shared C g p s) r := by
  obtain ⟨y,hy⟩ := (Parity.flipBy s).surjective r
  change Parity.combine s y = r at hy
  subst r
  have he : Parity.combine (Parity.combine s y) x = Parity.combine s (Parity.combine y x) := by
    funext j; simp [Parity.combine]
  rw [he]
  funext j
  obtain ⟨L,hl⟩ := phase_linear g p (Parity.combine s (Parity.combine y x)) j
  obtain ⟨K,hk⟩ := phase_linear g p (Parity.combine s y) j
  rw [← hl,← hk,shared]
  simp only [map_sum,piece,map_sub]
  simp only [hl,hk,read]
  simp only [Parity.combine,hx.1,hx.2,Bool.xor_false]

def mixPhase (r x : Bits n) : Body :=
  phase g p (shared C g p (Parity.combine r x)) r

theorem aligned (r x : Bits n) (hx : free C x) (i : Fin m) (u : Bits h) :
    mixPhase C g p r (Parity.combine x (offsetAt C i u)) +
      low g p (h+1) (Parity.combine r x) = -reset g p (Parity.combine r x) := by
  let s := Parity.combine r (Parity.combine x (offsetAt C i u))
  have hs : Parity.combine s (offsetAt C i u) = Parity.combine r x := by
    funext j
    simp [s,Parity.combine]
  have ho := Tagged.offset C g p s i u
  change phase g p (shared C g p s) (Parity.combine s (offsetAt C i u)) + _ = _ at ho
  simp only [hs,unchanged C g p s r x hx] at ho
  exact ho

theorem silent (r x : Bits n)
    (hx : ∀ i a, x (C.pos a) = x (C.slot i a)) : mixPhase C g p r x = 0 := by
  let s := Parity.combine r x
  have he : Parity.combine s x = r := by funext j; simp [s,Parity.combine]
  change phase g p (shared C g p s) r = 0
  rw [← he]
  funext j
  obtain ⟨L,hl⟩ := phase_linear g p (Parity.combine s x) j
  rw [← hl,shared]
  simp only [map_sum,piece,map_sub]
  simp only [hl,read]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun a _ ↦ ?_
  rw [hx i a,sub_self]

variable (R rounds : ℕ) (D : Observer g n p)
local notation "χ" => UniformInterval.sample q R rounds

noncomputable def gap (r : Bits n) (v : Body) :=
  response g p χ D r (v + reset g p r)

noncomputable def shifted (r x : Bits n) :=
  gap g p R rounds D r (-reset g p (Parity.combine r x))

theorem physical (r x : Bits n) (hx : free C x) (i : Fin m) (u : Bits h) :
    |shifted g p R rounds D r x -
      gap g p R rounds D r (mixPhase C g p r (Parity.combine x (offsetAt C i u)))| ≤
      Reduction.loss M R rounds (2^(h+1)) := by
  unfold shifted gap response
  rw [sub_sub_sub_cancel_right,average,average,← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun A _ ↦ ?_)
  have he (z : Body) : -reset g p r + (z + reset g p r) = z := by abel
  rw [he,he,← aligned C g p r x hx i u,← add_assoc]
  exact noise g p R rounds D (Parity.combine r x) A _

theorem fixed_secret (x : Bits n) (f : ℝ → ℝ) :
    (𝔼 s, f (Tagged.model C g p R rounds D s x)) =
    𝔼 r, f (gap g p R rounds D r (mixPhase C g p r x)) := by
  refine Fintype.expect_equiv (Parity.flipBy x) _ _ fun s ↦ ?_
  have he : Parity.flipBy x s = Parity.combine s x := by
    funext i; simp [Parity.flipBy,Parity.combine,Bool.xor_comm]
  have hs : Parity.combine (Parity.combine s x) x = s := by funext i; simp [Parity.combine]
  rw [he,mixPhase,hs]
  rfl

/-- Fix the signal secret first. The encryption secret then varies on a face.
The layout and exterior bits may depend on the fixed signal secret. -/
theorem signal_faces {b : ℝ}
    (hc : ∀ e : Fin d ⊕ Fin (n-d) ≃ Fin n, Controlled g p e χ D b)
    (t : Bits n) : smallOn d b
      (fun x ↦ shifted g p R rounds D (Parity.combine t x) x) := by
  have he : (fun x ↦ shifted g p R rounds D (Parity.combine t x) x) =
      moved (affine g p χ D (0,-reset g p t)) t := by
    funext x
    have hx : Parity.combine (Parity.combine t x) x = t := by
      funext i; simp [Parity.combine]
    simp [shifted,hx,gap,moved,affine,phase]
  rw [he]
  apply Flux.shift
  intro e c
  simp_rw [Edges.restrict]
  exact exterior_bound _ _ _ _ _ (hc e) _ _

theorem absolute_faces {b : ℝ}
    (hc : ∀ e : Fin d ⊕ Fin (n-d) ≃ Fin n, Controlled g p e χ D b) :
    smallOn d b (fun x ↦ 𝔼 r, |shifted g p R rounds D r x|) := by
  have he (x : Bits n) : (𝔼 r, |shifted g p R rounds D r x|) =
      𝔼 t, |shifted g p R rounds D (Parity.combine t x) x| := by
    symm
    refine Fintype.expect_equiv (Parity.flipBy x) _ _ fun t ↦ ?_
    have hx : Parity.flipBy x t = Parity.combine t x := by
      funext i; simp [Parity.flipBy,Parity.combine,Bool.xor_comm]
    rw [hx]
  simp_rw [he]
  apply Pairs.closed
  intro t e c
  simp only [abs_abs]
  exact signal_faces g p R rounds D hc t e c

variable [NeZero m]

theorem common (x : Bits n) (hx : free C x) :
    |(𝔼 r, shifted g p R rounds D r x) -
      plain C (Tagged.model C g p R rounds D) x| ≤ Reduction.loss M R rounds (2^(h+1)) := by
  let F := Tagged.model C g p R rounds D
  have he : plain C F x = 𝔼 i, 𝔼 u, 𝔼 r,
      gap g p R rounds D r (mixPhase C g p r (Parity.combine x (offsetAt C i u))) := by
    rw [plain,Finset.expect_comm]
    refine Finset.expect_congr rfl fun i _ ↦ ?_
    rw [Finset.expect_comm]
    refine Finset.expect_congr rfl fun u _ ↦ ?_
    have hc : Parity.combine (offsetAt C i u) x = Parity.combine x (offsetAt C i u) := by
      funext j; simp [Parity.combine,Bool.xor_comm]
    simp only [moved,hc]
    exact fixed_secret C g p R rounds D _ id
  have hs {α : Type} [Fintype α] [Nonempty α] (a : ℝ) (f : α → ℝ) :
      a - (𝔼 i, f i) = 𝔼 i, (a - f i) := by
    rw [Finset.expect_sub_distrib,Finset.expect_const Finset.univ_nonempty]
  rw [he,hs]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun i _ ↦ ?_)
  rw [hs]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun u _ ↦ ?_)
  rw [← Finset.expect_sub_distrib]
  exact (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun r _ ↦
    physical C g p R rounds D r x hx i u)

theorem original :
    advantage g n p χ D = |𝔼 r, shifted g p R rounds D r Parity.emptyBits| := by
  have he (r : Bits n) : Parity.combine r Parity.emptyBits = r := by
    funext i; simp [Parity.combine,Parity.emptyBits]
  simp only [genuine_gap,shifted,gap,he,neg_add_cancel]

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

variable {P : Polynomial ℕ} (D : ∀ k, ViewObserver k)
  (Y : ∀ k, Bits (dimension k) → List (Bits (dimension k)))
  {H J : ℕ → ℕ} [∀ k, NeZero (J k)]
  (L : ∀ k, Family (dimension k) (H k) (J k))

noncomputable def profile (k : ℕ) (x : Bits (dimension k)) :=
  𝔼 r, shifted (native k) (publicSamples k) (wideRadius k) (retries k) (D k) r x

theorem direct (hl : Hard cubic) (hd : Small D P) :
    ∃ b : ℕ → ℝ, negligible (fun k ↦ ENNReal.ofReal (b k)) ∧
      ∀ k, smallOn (cubic k) (b k) (fun x ↦ 𝔼 r,
        |shifted (native k) (publicSamples k) (wideRadius k) (retries k) (D k) r x|) := by
  obtain ⟨b,hb,hu⟩ := uniform_menu P 1 hl
  refine ⟨b,hb,fun k ↦ absolute_faces _ _ _ _ _ ?_⟩
  intro e a t
  exact hu k _ (hd k) e (fun _ ↦ a) (fun _ ↦ t) (fun _ ↦ ⟨0,by simp⟩)

theorem uniform_profile (hl : Hard cubic) (hd : Small D P)
    (l : ℕ) (hm : ∀ k s, (Y k s).length ≤ l) :
    ∃ β : ℕ → ℝ, negligible (fun k ↦ ENNReal.ofReal (β k)) ∧
      ∀ k, 1 ≤ k → ∀ x, free (L k) x →
        |profile D k x - synth (Pairs.terms D Y L k) x| ≤ β k := by
  obtain ⟨b,hb,hu⟩ := uniform_menu P 1 hl
  have he := Mask.Transport.Flood.loss_negligible (fun k ↦ 2^(H k+1)) (2 * Flip.Original.size) (by
    intro k
    rw [Polynomial.eval_mul,Polynomial.eval_ofNat,Flip.Original.size_eq,pow_succ']
    have hw : 0 < GSWOneCircular.weight k := by unfold GSWOneCircular.weight; positivity
    exact (Nat.mul_le_mul_left 2 (width (L k).toLabels)).trans
      ((Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (by omega))))
  refine ⟨_,negligible_ofReal_add he (Pairs.decay hb l),?_⟩
  intro k hk x hx
  have hc : ∀ e : LayoutAt cubic k,
      Controlled (native k) (publicSamples k) e (fresh k) (D k) (b k) := by
    intro e a t
    exact hu k _ (hd k) e (fun _ ↦ a) (fun _ ↦ t) (fun _ ↦ ⟨0,by simp⟩)
  have hb0 := (Finset.expect_nonneg fun _ _ ↦ abs_nonneg _).trans
    (hc (Prefix.splitAt (Block.fits k)) 0 0)
  refine (abs_sub_le _ _ _).trans (add_le_add
    (common (L k) _ _ _ _ (D k) x hx) ?_)
  apply Pairs.uniform _ _ _ (by omega) (full_span k) hb0 _ _ (hm k)
  · intro s x
    have hp (X : ProbComp Bool) : (Pr[= true | X]).toReal ≤ 1 := by
      rw [← ENNReal.toReal_one]
      exact ENNReal.toReal_mono ENNReal.one_ne_top probOutput_le_one
    unfold Tagged.model moved affine response complete score
    rw [abs_sub_le_iff]
    exact ⟨(sub_le_self _ ENNReal.toReal_nonneg).trans (hp _),
      (sub_le_self _ ENNReal.toReal_nonneg).trans (hp _)⟩
  intro s
  apply Flux.shift
  intro e c
  simp_rw [Edges.restrict]
  exact exterior_bound _ _ _ _ _ (hc e) _ _

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Separate.Cube.Adaptive.Threshold.Edges.Flux.Hadamard.Tagged.Reindexed
