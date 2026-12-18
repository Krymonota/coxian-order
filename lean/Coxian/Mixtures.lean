module

public import Coxian.FromMatrix

/-! A common serial representation for arbitrary probability rows. -/
@[expose] public noncomputable section

namespace Coxian.Greedy
open scoped Matrix

variable {ι : Type*} [Fintype ι]

/-- Mix columns of equally long rows. The resulting row can be chosen
before the argument of the transform is specified. -/
private lemma mix_rows (a : ι → ℝ) (ha : Nonneg a)
    (rs : List ℝ) (P : ι → List ℝ)
    (hl : ∀ i, (P i).length = rs.length)
    (hp : ∀ i, ∀ p ∈ P i, 0 ≤ p) :
    ∃ ps : List ℝ, ps.length = rs.length ∧ (∀ p ∈ ps, 0 ≤ p) ∧
      ∀ s : ℝ, serial s rs ps = ∑ i, a i * serial s rs (P i) := by
  induction rs generalizing P with
  | nil =>
    refine ⟨[], rfl, by simp, ?_⟩
    intro s
    simp [serial]
  | cons x rs ih =>
    let front := fun i => (P i).headD 0
    let rest := fun i => (P i).tail
    have hsplit (i) : P i = front i :: rest i := by
      have h := hl i
      unfold front rest
      cases he : P i with
      | nil => simp [he] at h
      | cons => rfl
    have hfront (i) : 0 ≤ front i := hp i _ (by rw [hsplit i]; exact List.mem_cons_self)
    have hrest (i) : (rest i).length = rs.length := by
      simp [rest, hl i]
    have hpos (i) (p) (h : p ∈ rest i) : 0 ≤ p := hp i _ (List.mem_of_mem_tail h)
    obtain ⟨ps, hlen, hps, hv⟩ := ih rest hrest hpos
    refine ⟨(∑ i, a i * front i) :: ps, by simp [hlen],
      List.forall_mem_cons.mpr ⟨Finset.sum_nonneg (fun i _ => mul_nonneg (ha i) (hfront i)), hps⟩, ?_⟩
    intro s
    rw [serial, hv, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [hsplit i, serial]
    ring

/-- All starts share the rates. For each start a single probability
row works for all nonnegative transform arguments, including zero. -/
theorem uniform_mixtures_paths [DecidableEq ι] (T : Matrix ι ι ℝ) (hT : Metzler T)
    (hexit : Nonneg (-(T *ᵥ (fun _ => 1))))
    (hsplit : T.charpoly.Splits) (hneg : ∀ x ∈ T.charpoly.roots, x < 0) :
    ∃ out : List ℝ, (∀ a ∈ out, 0 < a) ∧ out.Pairwise (· ≥ ·) ∧
      out.length ≤ Fintype.card ι * ((Fintype.card ι + 1) / 2) ∧
      (∀ i, (∀ k, k+1 < Fintype.card ι → ¬ExitWalk T (-(T *ᵥ (fun _ => 1))) k i) →
        out.length ≤ (Fintype.card ι + 1)^2/4) ∧
      ∀ α : ι → ℝ, Nonneg α → (∑ i, α i) = 1 →
        ∃ ps : List ℝ, ps.length = out.length ∧ (∀ p ∈ ps, 0 ≤ p) ∧ ps.sum = 1 ∧
          ∀ s : ℝ, 0 ≤ s →
            α ⬝ᵥ ((s • (1 : Matrix ι ι ℝ) - T)⁻¹ *ᵥ (-(T *ᵥ (fun _ => 1)))) =
              serial s out ps := by
  obtain ⟨out, P, ho, hs, hb, hpath, hw, hr⟩ := uniform_resolvent_paths T hT hexit hsplit hneg
  refine ⟨out, ho, hs, hb, hpath, ?_⟩
  intro α ha hsum
  obtain ⟨ps, hl, hp, hv⟩ := mix_rows α ha out P
    (fun i => (hw i).1) (fun i => (hw i).2.1)
  refine ⟨ps, hl, hp, ?_, ?_⟩
  · rw [← serial_zero ho hl, hv, ← hsum]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [serial_zero ho (hw i).1, (hw i).2.2, mul_one]
  · intro s h
    rw [hr s h, hv]
    rfl

/-- The uniform estimate without retaining the path information. -/
theorem uniform_mixtures [DecidableEq ι] (T : Matrix ι ι ℝ) (hT : Metzler T)
    (hexit : Nonneg (-(T *ᵥ (fun _ => 1))))
    (hsplit : T.charpoly.Splits) (hneg : ∀ x ∈ T.charpoly.roots, x < 0) :
    ∃ out : List ℝ, (∀ a ∈ out, 0 < a) ∧ out.Pairwise (· ≥ ·) ∧
      out.length ≤ Fintype.card ι * ((Fintype.card ι + 1) / 2) ∧
      ∀ α : ι → ℝ, Nonneg α → (∑ i, α i) = 1 →
        ∃ ps : List ℝ, ps.length = out.length ∧ (∀ p ∈ ps, 0 ≤ p) ∧ ps.sum = 1 ∧
          ∀ s : ℝ, 0 ≤ s →
            α ⬝ᵥ ((s • (1 : Matrix ι ι ℝ) - T)⁻¹ *ᵥ (-(T *ᵥ (fun _ => 1)))) =
              serial s out ps := by
  obtain ⟨out, ho, hs, hb, _, hm⟩ := uniform_mixtures_paths T hT hexit hsplit hneg
  exact ⟨out, ho, hs, hb, hm⟩

end Coxian.Greedy
