import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

namespace GoldbachCover744
open Finset

/-- Double counting finds one candidate meeting at least a `1/b` share of U. -/
private theorem pick (U P : Finset ℕ) (e : ℕ → ℕ → Bool) (d b : ℕ)
    (hu : U.Nonempty) (hd : 0 < d) (hp : P.card ≤ b*d)
    (hdeg : ∀ n ∈ U, d ≤ (P.filter fun p => e n p = true).card) :
    ∃ p ∈ P, U.card ≤ b * (U.filter fun n => e n p = true).card := by
  classical
  obtain ⟨n, hn⟩ := hu
  have hP : P.Nonempty := Finset.card_pos.mp ((hd.trans_le (hdeg n hn)).trans_le
    (Finset.card_filter_le _ _))
  let hits := fun p => (U.filter fun n => e n p = true).card
  obtain ⟨p, hmem, hmax⟩ := P.exists_max_image hits hP
  have hcount : U.card * d ≤ P.card * hits p :=
    Finset.card_mul_le_card_mul (fun n q => e n q = true) (s := U) (t := P) hdeg hmax
  have h : U.card * d ≤ (b * hits p) * d := calc
    U.card * d ≤ P.card * hits p := hcount
    _ ≤ (b*d) * hits p := Nat.mul_le_mul_right _ hp
    _ = (b * hits p) * d := by ring
  exact ⟨p, hmem, (Nat.le_of_mul_le_mul_right h hd)⟩

/-- Spend one pick per step until at most A targets remain. Above A, the
    chosen vertex pays back at least A units of the potential b * |U|. -/
private theorem shrink (P : Finset ℕ) (e : ℕ → ℕ → Bool) (d b A : ℕ)
    (hd : 0 < d) (hb : 0 < b) (hp : P.card ≤ b*d) (t : ℕ) :
    ∀ U : Finset ℕ, (∀ n ∈ U, d ≤ (P.filter fun p => e n p = true).card) →
      b*U.card ≤ b*A + t*A → ∃ B ⊆ P, B.card ≤ t ∧ ∃ V ⊆ U,
      V.card ≤ A ∧ ∀ n ∈ U, n ∈ V ∨ ∃ p ∈ B, e n p = true := by
  classical
  induction t with
  | zero =>
    intro U hdeg hbound
    simp only [zero_mul, add_zero] at hbound
    exact ⟨∅, empty_subset _, by simp, U, Subset.rfl,
      Nat.le_of_mul_le_mul_left hbound hb, fun n hn => Or.inl hn⟩
  | succ t ih =>
    intro U hdeg hbound
    by_cases hsmall : U.card ≤ A
    · exact ⟨∅, empty_subset _, by simp, U, Subset.rfl, hsmall, fun n hn => Or.inl hn⟩
    obtain ⟨p, hpP, hhit⟩ := pick U P e d b (Finset.card_pos.mp (by omega)) hd hp hdeg
    let V := U.filter fun n => ¬ e n p = true
    have hVU : V ⊆ U := filter_subset _ _
    have hpartition : (U.filter fun n => e n p = true).card + V.card = U.card :=
      Finset.card_filter_add_card_filter_not _
    have decrease : b*V.card + A ≤ b*U.card := calc
      b*V.card + A ≤ b*V.card + b*(U.filter fun n => e n p = true).card := by omega
      _ = b*U.card := by rw [← hpartition, Nat.mul_add]; omega
    rw [Nat.succ_mul] at hbound
    obtain ⟨B, hBP, hsize, W, hWV, hW, hcover⟩ := ih V
      (fun n hn => hdeg n (hVU hn)) (by omega)
    refine ⟨insert p B, insert_subset hpP hBP, (card_insert_le _ _).trans (by omega),
      W, hWV.trans hVU, hW, ?_⟩
    intro n hn
    by_cases hh : e n p = true
    · exact Or.inr ⟨p, mem_insert_self _ _, hh⟩
    rcases hcover n (mem_filter.mpr ⟨hn, hh⟩) with h | ⟨q, hq, hqe⟩
    · exact Or.inl h
    · exact Or.inr ⟨q, mem_insert_of_mem hq, hqe⟩

/-- Each batch of b picks halves a power-of-two bound on the residual size. -/
private theorem cover (P : Finset ℕ) (e : ℕ → ℕ → Bool) (d b : ℕ)
    (hd : 0 < d) (hb : 0 < b) (hp : P.card ≤ b*d) (j : ℕ) :
    ∀ T : Finset ℕ, T.card ≤ 2^j → (∀ n ∈ T, d ≤ (P.filter fun p => e n p = true).card) →
      ∃ B ⊆ P, B.card ≤ j*b+1 ∧ ∀ n ∈ T, ∃ p ∈ B, e n p = true := by
  classical
  induction j with
  | zero =>
    intro T hT hdeg
    by_cases hempty : T = ∅
    · subst T; exact ⟨∅, empty_subset _, by simp, by simp⟩
    obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
    obtain ⟨p, hp'⟩ := Finset.card_pos.mp (hd.trans_le (hdeg a ha))
    obtain ⟨hpP, hea⟩ := mem_filter.mp hp'
    refine ⟨{p}, singleton_subset_iff.mpr hpP, by simp, ?_⟩
    intro n hn
    have heq : n = a := Finset.card_le_one.mp (by simpa using hT) n hn a ha
    exact ⟨p, by simp, by simpa only [heq] using hea⟩
  | succ j ih =>
    intro T hT hdeg
    have initial : b*T.card ≤ b*2^j+b*2^j := calc
      b*T.card ≤ b*(2^(j+1)) := Nat.mul_le_mul_left _ hT
      _ = _ := by rw [pow_succ]; ring
    obtain ⟨B, hBP, hB, V, hVT, hV, hfirst⟩ := shrink P e d b (2^j) hd hb hp b T hdeg initial
    obtain ⟨D, hDP, hD, hlast⟩ := ih V hV (fun n hn => hdeg n (hVT hn))
    refine ⟨B ∪ D, union_subset hBP hDP, (card_union_le _ _).trans ?_, ?_⟩
    · rw [Nat.succ_mul]; omega
    · intro n hn
      rcases hfirst n hn with hv | ⟨p, hpB, he⟩
      · obtain ⟨p, hpD, he⟩ := hlast n hv
        exact ⟨p, mem_union_right _ hpD, he⟩
      · exact ⟨p, mem_union_left _ hpB, he⟩

end GoldbachCover744

open Finset in
theorem Conjectures.Cuts.Task744db76e3724fd41c764bde6
    (k : ℕ) (T P : Finset ℕ) (edge : ℕ → ℕ → Bool)
    (hT : T.card ≤ 16^(k+1)) (hP : P.card ≤ 16^(k+1))
    (hdeg : ∀ n ∈ T, 8^k ≤ (P.filter (fun p => edge n p = true)).card) :
    ∃ B ⊆ P, B.card ≤ 80*4^k ∧ ∀ n ∈ T, ∃ p ∈ B, edge n p = true := by
  classical
  have hpool : 16^(k+1) = 16*2^k*8^k := by calc 16^(k+1) = 16 * (2*8)^k := by rw [pow_succ]; ring
                                      _ = 16*2^k*8^k := by rw [mul_pow]; ring
  have hscale : (16:ℕ)^(k+1) = 2^(4*(k+1)) := by rw [pow_mul]; norm_num
  obtain ⟨B, hBP, hsize, hh⟩ := GoldbachCover744.cover P edge (8^k) (16*2^k)
    (by positivity) (by positivity) (hP.trans_eq hpool) (4*(k+1)) T (hT.trans_eq hscale) hdeg
  have linearBound (i : ℕ) : i+1 ≤ 2^i := by induction i with
    | zero => decide
    | succ k ih => rw [pow_succ]; omega
  have hlinear := linearBound k
  have hcost : (4*(k+1))*(16*2^k) ≤ (4*2^k)*(16*2^k) := by gcongr
  have hsquare : (4:ℕ)^k = (2^k)*(2^k) := by rw [← mul_pow]; norm_num
  refine ⟨B, hBP, hsize.trans ?_, hh⟩
  rw [hsquare]
  have hpos : 0 < (2:ℕ)^k * 2^k := by positivity
  nlinarith
