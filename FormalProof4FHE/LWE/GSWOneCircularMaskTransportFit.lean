import FormalProof4FHE.LWE.GSWOneCircularMaskTransportLayerFamily

/-! # Fitting affine corrections using exchanges at one anchor -/

open scoped FormalProof4FHE
namespace FormalProof4FHE.LWE.GSWOneCircular.Mask.Transport.Layer.Fit
open TFHE.NoiseBounds

variable {d q : ℕ} (F : Finset (Fin d) → ZMod q) (B : Finset (Fin d))
local notation "Sets" => Finset (Fin d)

/-- A certificate on just the weight-two inputs. The potentials are proof witnesses. -/
def Pairs (L : ℕ) : Prop :=
  ∃ (p : Fin d → ZMod q) (c : ZMod q), ∀ i j, i ≠ j →
    magnitude (F {i,j} - (p i + p j + c)) ≤ L

def curvature (L : ℕ) : Prop :=
  ∀ S : Sets, ∀ i j u v, i ∉ S → j ∈ S → u ∉ S → v ∈ S → i ≠ u → j ≠ v →
    magnitude (diff (diff F i j) u v S) ≤ L

def coeff (i : Fin d) : ZMod q :=
  if h : B.Nonempty ∧ Bᶜ.Nonempty then
    let p := B.min' h.1
    let r := Bᶜ.min' h.2
    if i ∈ B then diff F r p B - diff F r i B else diff F i p B
  else 0

def intercept := F B - ∑ i ∈ B, coeff F B i
def residual (S : Sets) := F S - (∑ i ∈ S, coeff F B i) - intercept F B

theorem anchor_zero : residual F B B = 0 := sub_self _

theorem first (i j : Fin d) (hi : i ∉ B) (hj : j ∈ B) :
    residual F B (step i j B) = diff F i j B - coeff F B i + coeff F B j := by
  have hs := Finset.add_sum_erase B (coeff F B) hj
  unfold residual intercept diff
  rw [step, Finset.sum_insert (by simp [hi]), ← hs]
  abel

theorem zero_coeff (i : Fin d) : coeff (fun _ ↦ (0 : ZMod q)) B i = 0 := by
  unfold coeff
  split <;> simp [diff]

theorem zero_intercept : intercept (fun _ ↦ (0 : ZMod q)) B = 0 := by
  simp [intercept, zero_coeff]

variable [NeZero q]

theorem zero_le (L : ℕ) : magnitude (0 : ZMod q) ≤ L := by
  simpa [magnitude] using (centeredRepr_natCast_natAbs_le (q := q) 0).trans (Nat.zero_le L)

theorem of_pairs (L : ℕ) (hq : Quadratic F) (hp : Pairs F L) :
    curvature F (4*L) := by
  obtain ⟨p,c,h⟩ := hp
  intro S i j u v ai bj au bv iu jv
  have ij : i ≠ j := by grind
  have iv : i ≠ v := by grind
  have uj : u ≠ j := by grind
  have uv : u ≠ v := by grind
  rw [hq i j u v iu jv S {j,v} ai bj au bv (by simp [ij,iv]) (by simp)
    (by simp [uj,uv]) (by simp)]
  let E := fun x y ↦ F {x,y} - (p x + p y + c)
  have he : diff (diff F i j) u v {j,v} = (E i u - E j u) - (E i v - E j v) := by
    have h1 : step u v {j,v} = {j,u} := by ext; simp [step]; grind
    have h2 : step i j {j,u} = {i,u} := by ext; simp [step]; grind
    have h3 : step i j {j,v} = {i,v} := by ext; simp [step]; grind
    simp only [diff,h1,h2,h3,E]
    abel
  rw [he, show 4*L = (L+L)+(L+L) by omega]
  exact (centeredRepr_sub_natAbs_le _ _).trans (Nat.add_le_add
    ((centeredRepr_sub_natAbs_le _ _).trans (Nat.add_le_add (h i u iu) (h j u uj.symm)))
    ((centeredRepr_sub_natAbs_le _ _).trans (Nat.add_le_add (h i v iv) (h j v jv))))

theorem first_bound (L : ℕ) (h : curvature F L) (i j : Fin d) (hi : i ∉ B) (hj : j ∈ B) :
    magnitude (residual F B (step i j B)) ≤ L := by
  have hn : B.Nonempty ∧ Bᶜ.Nonempty := ⟨⟨j,hj⟩,⟨i,Finset.mem_compl.mpr hi⟩⟩
  let p := B.min' hn.1
  let r := Bᶜ.min' hn.2
  have hp : p ∈ B := Finset.min'_mem _ _
  have hr : r ∉ B := Finset.mem_compl.mp (Finset.min'_mem _ _)
  rw [first F B i j hi hj]
  simp only [coeff, dite_eq_left hn, hi, hj, ↓reduceIte]
  change magnitude (diff F i j B - diff F i p B + (diff F r p B - diff F r j B)) ≤ L
  by_cases a : i = r
  · rw [a, show diff F r j B - diff F r p B + (diff F r p B - diff F r j B) = 0 by abel]
    exact zero_le _
  by_cases b : j = p
  · rw [b, sub_self, sub_self, add_zero]
    exact zero_le _
  have he : diff F i j B - diff F i p B + (diff F r p B - diff F r j B) =
      diff (diff F i r) p j (step r p B) := by
    have h1 : step p j (step r p B) = step r j B := by ext; simp [step]; grind
    have h2 (x : Fin d) (hx : x ∈ B) : step i r (step r x B) = step i x B := by
      ext; simp [step]; grind
    simp only [diff,h1,h2 j hj,h2 p hp]
    abel
  rw [he]
  apply h <;> simp [step] <;> grind

theorem local_bound (L : ℕ) (h : curvature F L) : Local (residual F B) B (3*L) := by
  intro S hs hd
  by_cases hz : (S \ B).card = 0
  · rw [base_eq B S hs hz, anchor_zero]
    exact zero_le _
  by_cases ho : (S \ B).card = 1
  · obtain ⟨i,j,T,hi,hj,_,_,ht,hm,he,_,_⟩ := back B S 0 hs ho
    rw [← he, base_eq B T ht hm]
    exact (first_bound F B L h i j hi hj).trans (by omega)
  obtain ⟨i,j,T,hi,hj,it,jt,ht,hm,he,_,_⟩ := back B S 1 hs (by omega)
  obtain ⟨u,v,U,hu,hv,_,_,hh,hz,hx,ut,vt⟩ := back B T 0 ht hm
  rw [base_eq B U hh hz] at hx
  have ha : residual F B S = residual F B (step i j B) + residual F B (step u v B) +
      diff (diff F i j) u v B := by
    have ht' := Finset.add_sum_erase T (coeff F B) jt
    rw [first F B i j hi hj, hx, ← he]
    unfold diff residual intercept
    rw [hx, step, Finset.sum_insert (by simp [it]), ← ht']
    abel
  rw [ha, show 3*L = L+L+L by omega]
  exact (centeredRepr_add_natAbs_le _ _).trans (Nat.add_le_add
    ((centeredRepr_add_natAbs_le _ _).trans (Nat.add_le_add
      (first_bound F B L h i j hi hj) (first_bound F B L h u v hu hv)))
    (h B i j u v hi hj hu hv (by grind) (by grind)))

end FormalProof4FHE.LWE.GSWOneCircular.Mask.Transport.Layer.Fit
