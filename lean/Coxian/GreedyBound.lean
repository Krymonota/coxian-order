module

public import Coxian.GreedyRows

/-!
# A common ordered nonnegative prefix list for a Metzler matrix

Given any descending positive real list annihilating the input, the
greedy rule terminates. The output is sorted by adjacent exchanges.
Both the row-sensitive and dimension-only bounds hold for this same
list. No assumptions of irreducibility or distinct rates are used.
-/

@[expose] public noncomputable section

namespace Coxian.Greedy
open scoped Classical

variable {ι : Type*} [Fintype ι]
variable {T : ι → ι → ℝ} {q : ι → ℝ} {rs : List ℝ}

/-- The current and all later proper prefix states are nonnegative,
every rate is positive, and the final state is zero. -/
def Feasible (T : ι → ι → ℝ) (q : ι → ℝ) : List ℝ → Prop
  | [] => q = 0
  | a :: xs => Nonneg q ∧ 0 < a ∧ Feasible T (step T a q) xs

lemma Feasible.nonneg (h : Feasible T q rs) : Nonneg q := by
  cases rs with
  | nil =>
    change q = 0 at h
    intro i
    simp [h]
  | cons => exact h.1

/-- The selected rate is the next true rate, or it creates a contact
on a coordinate with strictly positive incoming value. -/
theorem greedy_choice (hT : Metzler T) (hq : Nonneg q) (a : ℝ) :
    ∃ x : ℝ, a ≤ x ∧ Nonneg (step T x q) ∧
      (x = a ∨ ∃ i, 0 < q i ∧ step T x q i = 0) := by
  let f : ι → ℝ := fun i => if 0 < q i then -action T q i / q i else a
  let candidates := insert a (Finset.univ.image f)
  have ha : a ∈ candidates := by simp [candidates]
  obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image candidates id ⟨a, ha⟩
  have hax : a ≤ x := hmax a ha
  have hn : Nonneg (step T x q) := by
    intro i
    rcases (hq i).eq_or_lt with hz | hp
    · exact step_at_zero hT hq hz.symm x
    have hmem : f i ∈ candidates := Finset.mem_insert.mpr (.inr
      (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
    have hb : f i ≤ x := hmax _ hmem
    simp only [f, hp, ite_true] at hb
    have := (div_le_iff₀ hp).mp hb
    unfold step
    linarith
  refine ⟨x, hax, hn, ?_⟩
  rcases Finset.mem_insert.mp hx with he | hmem
  · exact .inl he
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hmem
  by_cases hp : 0 < q i
  · right
    refine ⟨i, hp, ?_⟩
    simp [step, f, hp, div_mul_cancel₀ _ hp.ne']
  · left
    simp [f, hp]

/-- Every recursive call strictly decreases the natural-number budget. -/
theorem greedy_unsorted (hT : Metzler T) (hq : Nonneg q)
    (hp : ∀ a ∈ rs, 0 < a) (hs : rs.Pairwise (· ≥ ·))
    (hz : finalState T q rs = 0) :
    ∃ out, Feasible T q out ∧ rs.Sublist out ∧ out.length ≤ fuel T q rs := by
  generalize he : fuel T q rs = n
  induction n using Nat.strongRecOn generalizing q rs with
  | _ n ih =>
    cases rs with
    | nil =>
      exact ⟨[], hz, .slnil, Nat.zero_le _⟩
    | cons a rs =>
      obtain ⟨ha, hs'⟩ := List.pairwise_cons.mp hs
      have ha0 := hp a (by simp)
      obtain ⟨x, hax, hn, heq⟩ := greedy_choice hT hq a
      rcases hax.eq_or_lt with h | h
      · subst x
        have hlt : fuel T (step T a q) rs < n := he ▸ fuel_true T q a rs
        have hp' : ∀ b ∈ rs, 0 < b := fun b hb => hp b (by simp [hb])
        obtain ⟨out, hv, hsub, hlen⟩ := ih _ hlt hn hp' hs' hz rfl
        exact ⟨a :: out, ⟨hq, ha0, hv⟩, .cons_cons _ hsub, by simp only [List.length_cons]; omega⟩
      · obtain ⟨i, hi, hzero⟩ := heq.resolve_left h.ne'
        have hx : ∀ b ∈ a :: rs, b < x := by
          intro b hb
          rcases List.mem_cons.mp hb with rfl | hb
          · exact h
          exact lt_of_le_of_lt (ha b hb) h
        have hlt : fuel T (step T x q) (a :: rs) < n :=
          he ▸ fuel_extra hT hz hx hn hi hzero
        obtain ⟨out, hv, hsub, hlen⟩ :=
          ih _ hlt hn hp hs (final_zero_step hz x) rfl
        exact ⟨x :: out, ⟨hq, ha0.trans h, hv⟩, .cons _ hsub, by simp only [List.length_cons]; omega⟩

/-- One adjacent exchange changes only the intermediate state. -/
lemma feasible_swap {a b : ℝ} (hab : a ≤ b) (h : Feasible T q (a :: b :: rs)) :
    Feasible T q (b :: a :: rs) := by
  obtain ⟨hq, ha, hmid, hb, htail⟩ := h
  refine ⟨hq, hb, ?_, ha, ?_⟩
  · intro i
    have h := hmid i
    unfold step at *
    linarith [mul_le_mul_of_nonneg_right hab (hq i)]
  · rw [step_comm]
    exact htail

lemma feasible_insert {a : ℝ} (h : Feasible T q (a :: rs)) :
    Feasible T q (rs.orderedInsert (· ≥ ·) a) := by
  induction rs generalizing q with
  | nil => simpa using h
  | cons b rs ih =>
    rw [List.orderedInsert_cons]
    split
    · exact h
    · rename_i hnot
      obtain ⟨hq, hb, ht⟩ := feasible_swap (le_of_not_ge hnot) h
      exact ⟨hq, hb, ih ht⟩

lemma feasible_sort (h : Feasible T q rs) :
    Feasible T q (rs.insertionSort (· ≥ ·)) := by
  induction rs generalizing q with
  | nil => simpa using h
  | cons a rs ih =>
    obtain ⟨hq, ha, ht⟩ := h
    rw [List.insertionSort_cons]
    exact feasible_insert ⟨hq, ha, ih ht⟩

/-- Main theorem. Both length bounds hold for the same sorted common list,
which contains every original rate including multiplicities. -/
theorem common_list (hT : Metzler T) (hq : Nonneg q)
    (hp : ∀ a ∈ rs, 0 < a) (hs : rs.Pairwise (· ≥ ·))
    (hz : finalState T q rs = 0) :
    ∃ out, Feasible T q out ∧ out.Pairwise (· ≥ ·) ∧ rs.Sublist out ∧
      out.length ≤ rs.length + ∑ i, runs false (coeff T q i rs) ∧
      out.length ≤ rs.length + Fintype.card ι * ((rs.length-1)/2) := by
  obtain ⟨out, hv, hsub, hlen⟩ := greedy_unsorted hT hq hp hs hz
  have hslen := (List.perm_insertionSort (· ≥ ·) out).length_eq
  have hb := fuel_bounds T q rs
  refine ⟨out.insertionSort (· ≥ ·), feasible_sort hv, List.pairwise_insertionSort _ _,
    List.sublist_insertionSort hs hsub, ?_, ?_⟩
  · rw [hslen]
    exact hlen.trans hb.1
  · rw [hslen]
    exact hlen.trans hb.2

end Coxian.Greedy
