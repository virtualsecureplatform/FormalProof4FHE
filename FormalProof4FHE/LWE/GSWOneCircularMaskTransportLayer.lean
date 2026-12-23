import FormalProof4FHE.LWE.GSWOneCircularMaskTransportCopies

/-! # Quadratic interpolation by exchanges on a binary Hamming layer -/

open scoped FormalProof4FHE
namespace FormalProof4FHE.LWE.GSWOneCircular.Mask.Transport.Layer
open TFHE.NoiseBounds

variable {n q : ℕ} [NeZero q]
local notation "Sets" => Finset (Fin n)
abbrev magnitude (x : ZMod q) :=  (LatticeCrypto.centeredRepr x).natAbs

def step (i j : Fin n) (S : Sets) := insert i (S.erase j)

def diff (F : Sets → ZMod q) (i j : Fin n) (S : Sets) := F (step i j S) - F S

def Quadratic (F : Sets → ZMod q) : Prop :=
  ∀ i j u v : Fin n, i ≠ u → j ≠ v → ∀ S T : Sets,
    i ∉ S → j ∈ S → u ∉ S → v ∈ S →
    i ∉ T → j ∈ T → u ∉ T → v ∈ T →
    diff (diff F i j) u v S = diff (diff F i j) u v T

def Local (F : Sets → ZMod q) (B : Sets) (L : ℕ) : Prop :=
  ∀ S : Sets, S.card = B.card → (S \ B).card ≤ 2 → magnitude (F S) ≤ L

theorem back (B S : Sets) (k : ℕ) (h : S.card = B.card) (hk : (S \ B).card = k+1) :
    ∃ (u v : Fin n) (T : Sets), u ∉ B ∧ v ∈ B ∧ u ∉ T ∧ v ∈ T ∧
      T.card = B.card ∧ (T \ B).card = k ∧ step u v T = S ∧ u ∈ S ∧ v ∉ S := by
  have hv : (B \ S).card = k+1 := by
    rw [Finset.card_sdiff, Finset.inter_comm, ← h, ← Finset.card_sdiff, hk]
  obtain ⟨u,hu⟩ := Finset.card_pos.mp (show 0 < (S \ B).card by omega)
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < (B \ S).card by omega)
  obtain ⟨hu,hb⟩ := Finset.mem_sdiff.mp hu
  obtain ⟨hv,hs⟩ := Finset.mem_sdiff.mp hv
  have hn : u ≠ v := by grind
  refine ⟨u,v,step v u S,hb,hv,by simp [step, hn],by simp [step],?_,?_,?_,hu,hs⟩
  · rw [step, Finset.card_insert_of_notMem (by simp [hs]), Finset.card_erase_of_mem hu]
    have := Finset.card_pos.mpr ⟨u,hu⟩
    omega
  · have he : step v u S \ B = (S \ B).erase u := by ext; simp [step]; grind
    rw [he, Finset.card_erase_of_mem (by simp [hu,hb]), hk]
    omega
  · ext; simp [step]; grind

theorem near (B S : Sets) (i j : Fin n) (hi : i ∉ S) (hj : j ∈ S) :
    (step i j S).card = S.card ∧ (step i j S \ B).card ≤ (S \ B).card + 1 := by
  constructor
  · rw [step, Finset.card_insert_of_notMem (by simp [hi]), Finset.card_erase_of_mem hj]
    have := Finset.card_pos.mpr ⟨j,hj⟩
    omega
  · refine (Finset.card_le_card (show step i j S \ B ⊆ insert i (S \ B) from ?_)).trans
      (Finset.card_insert_le _ _)
    intro x
    simp [step]
    grind

theorem base_eq (B S : Sets) (h : S.card = B.card) (hz : (S \ B).card = 0) : S = B :=
  Finset.eq_of_subset_of_card_le (Finset.sdiff_eq_empty_iff_subset.mp
    (Finset.card_eq_zero.mp hz)) h.ge

variable (F : Finset (Fin n) → ZMod q) (B : Finset (Fin n)) (L : ℕ)

theorem slope (hq : Quadratic F) (hl : Local F B L) (i j : Fin n)
    (hi : i ∉ B) (hj : j ∈ B) (k : ℕ) (S : Sets) (h : S.card = B.card)
    (hk : (S \ B).card = k) (ai : i ∉ S) (aj : j ∈ S) :
    magnitude (diff F i j S) ≤ 2 * L + k * (4 * L) := by
  have small (T : Sets) (ht : T.card = B.card) (hd : (T \ B).card ≤ 1)
      (ti : i ∉ T) (tj : j ∈ T) : magnitude (diff F i j T) ≤ 2 * L := by
    obtain ⟨ha,hb⟩ := near B T i j ti tj
    refine (centeredRepr_sub_natAbs_le _ _).trans ?_
    rw [two_mul]
    exact Nat.add_le_add (hl _ (ha.trans ht) (by omega)) (hl _ ht (by omega))
  have start := small B rfl (by simp) hi hj
  induction k generalizing S with
  | zero => simpa [base_eq B S h hk] using start
  | succ k ih =>
    obtain ⟨u,v,T,ub,vb,ut,vt,ht,hd,he,us,vs⟩ := back B S k h hk
    have it : i ∉ T := by unfold step at he; grind
    have jt : j ∈ T := by unfold step at he; grind
    have hb := ih T ht hd it jt
    have hh := hq i j u v (by grind) (by grind) T B it jt ut vt hi hj ub vb
    have hh' : diff F i j S = diff F i j T + diff (diff F i j) u v B := by
      rw [← hh]
      change _ = _ + (diff F i j (step u v T) - diff F i j T)
      rw [he, add_sub_cancel]
    obtain ⟨hc,ha⟩ := near B B u v ub vb
    have hs := small (step u v B) hc (by simpa using ha)
      (by simp [step]; grind) (by simp [step]; grind)
    rw [hh', Nat.succ_mul k]
    refine (centeredRepr_add_natAbs_le _ _).trans ((Nat.add_le_add hb ((centeredRepr_sub_natAbs_le _ _).trans (Nat.add_le_add hs start))).trans ?_)
    omega

theorem interpolate (hq : Quadratic F) (hl : Local F B L) (S : Sets)
    (h : S.card = B.card) : magnitude (F S) ≤ L + n * (2 * L + n * (4 * L)) := by
  have hd : (S \ B).card ≤ n := by simpa using (Finset.card_le_univ (S \ B))
  refine le_trans ?_ (Nat.add_le_add_left (Nat.mul_le_mul_right (2 * L + n * (4 * L)) hd) L)
  generalize hk : (S \ B).card = k
  clear hd
  induction k generalizing S with
  | zero =>
    rw [base_eq B S h hk, zero_mul, add_zero]
    exact hl B rfl (by simp)
  | succ k ih =>
    obtain ⟨u,v,T,ub,vb,ut,vt,ht,hd,he,_,_⟩ := back B S k h hk
    have ha := slope F B L hq hl u v ub vb k T ht hd ut vt
    have hb := ih T ht hd
    have hn : k ≤ n := by simpa [hd] using (Finset.card_le_univ (T \ B))
    have hx : F S = F T + diff F u v T := by rw [diff, he, add_sub_cancel]
    rw [hx, Nat.succ_mul, ← add_assoc]
    exact (centeredRepr_add_natAbs_le _ _).trans (Nat.add_le_add hb
      (ha.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hn) _)))

end FormalProof4FHE.LWE.GSWOneCircular.Mask.Transport.Layer
