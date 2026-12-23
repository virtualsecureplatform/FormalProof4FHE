import FormalProof4FHE.LWE.GSWOneCircularStoredParityFeedbackDegreeIsolation

/-! # Output deviations from the affine interpolant -/

open scoped Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Feedback.Eliminate.Output
open Prediction (Bits)
open Interpolation
open ParitySpace (plus Space)
open Degree (Low)

variable {n : ℕ} (g : Map n)

def deviation (x : Bits n) := plus (g x) (Interpolation.fit g (indices n) x)

def Few (b : ℕ) : Prop :=
  ∃ d r : ℕ, 2^(d*r) ≤ b ∧ (Finset.univ.image (deviation g)).card ≤ 2^r ∧
    ∀ i, Low d (fun x ↦ deviation g x i)

theorem agreement (s x : Bits n) :
    agrees g s x = decide (deviation g x = deviation g s) := by
  apply decide_eq_decide.mpr
  have h (a b c d : Bool) : (a ^^ b ^^ c) = d ↔ (d ^^ a) = (c ^^ b) := by decide +revert
  rw [funext_iff,funext_iff]
  apply forall_congr'
  intro i
  simp only [deviation,plus,model,mix,origin,Bool.xor_false]
  exact h _ _ _ _

theorem covered {b : ℕ} (h : Few g b) (s : Bits n) (hs : g s = s) :
    Covered g b s := by
  obtain ⟨d,r,hb,hc,hl⟩ := h
  have he : Low (d*r) (agrees g s) := by
    rw [show agrees g s = _ from funext (agreement g s)]
    exact Degree.Isolation.fiber hl s r hc
  have hu : agrees g s s = true := by simp [agreement]
  have hm : model g s s = s := (through g s).trans hs
  have ht : Good (model g s) (solve (model g s)) s :=
    (invariant (flat g s) hm (indices n)).1
  exact ⟨⟨d*r,_,hb,he,⟨s,hu⟩,fun _ ↦ id⟩,
    ⟨d*r,_,hb,Degree.affine he ht.flat,⟨s,by rw [ht.keeps,hu]⟩,fun _ ↦ id⟩⟩

theorem flat_low {A : Map n} (ha : Flat A) (d : ℕ) (i : Fin n) :
    Low (d+1) (fun x ↦ A x i) := by
  intro j
  have hh : Degree.diff (fun x ↦ A x i) j =
      fun _ ↦ A (unit j) i ^^ A (origin n) i := by
    funext x
    simp only [Degree.diff,← Degree.unit_flip,plus,ha _ _ _,mix]
    simp
  rw [hh]
  exact Degree.constant d _

theorem degree {d : ℕ} (h : ∀ i, Low (d+1) (fun x ↦ g x i)) (i : Fin n) :
    Low (d+1) (fun x ↦ deviation g x i) := by
  simpa only [deviation,plus,mix,origin,Bool.xor_false] using!
    Degree.add (h i) (flat_low (flat_fit g (indices n)) d i)

theorem range_bound {L : Map n} (hl : Flat L) {D : Finset (Bits n)} (hd : Space D)
    (h : ∀ x, plus (g x) (L x) ∈ D) :
    (Finset.univ.image (deviation g)).card ≤ D.card := by
  have hh (I : List (Fin n)) (x : Bits n) : plus (Interpolation.fit g I x) (Interpolation.fit L I x) ∈ D := by
    induction I with
    | nil => exact h _
    | cons i I ih =>
      cases hx : x i
      · simpa [Interpolation.fit,hx,plus,mix] using ih
      have he : plus (Interpolation.fit g (i :: I) x) (Interpolation.fit L (i :: I) x) =
          plus (plus (Interpolation.fit g I x) (Interpolation.fit L I x))
            (plus (plus (g (origin n)) (L (origin n))) (plus (g (unit i)) (L (unit i)))) := by
        funext j
        simp [Interpolation.fit,hx,plus,mix,origin,Bool.xor_comm,Bool.xor_left_comm]
      rw [he]
      exact hd.add _ ih _ (hd.add _ (h _) _ (h _))
  apply Finset.card_le_card
  intro y hy
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hy
  have hr : Interpolation.fit L (indices n) x = L x := by
    rw [reconstruct hl (indices n) (List.nodup_finRange n)]
    simp [indices]
  have he : deviation g x = plus (plus (g x) (L x))
      (plus (Interpolation.fit g (indices n) x) (Interpolation.fit L (indices n) x)) := by
    rw [hr]
    funext j
    simp [deviation,plus,mix,origin,Bool.xor_left_comm,Bool.xor_comm]
  rw [he]
  exact hd.add _ (h _) _ (hh _ _)

theorem low_rank {d r b : ℕ} (hb : 2^((d+1)*r) ≤ b)
    (hg : ∀ i, Low (d+1) (fun x ↦ g x i)) {L : Map n} (hl : Flat L)
    {D : Finset (Bits n)} (hd : Space D) (hc : D.card ≤ 2^r)
    (h : ∀ x, plus (g x) (L x) ∈ D) : Few g b :=
  ⟨d+1,r,hb,(range_bound g hl hd h).trans hc,degree g hg⟩

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Feedback.Eliminate.Output
