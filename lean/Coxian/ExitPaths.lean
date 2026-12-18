module

public import Coxian.GreedySerial

/-!
# Shortest paths to an exit

A walk with k transitions to an exit needs k + 1 holding times.
At a first possible exit the shifted factors give a strictly positive
coefficient, independently of their shifts.
-/

@[expose] public noncomputable section

namespace Coxian.Greedy

variable {ι : Type*} {T : ι → ι → ℝ} {q : ι → ℝ}

/-- Exactly k off-diagonal jumps followed by an exit. -/
def ExitWalk (T : ι → ι → ℝ) (q : ι → ℝ) : ℕ → ι → Prop
  | 0, i => 0 < q i
  | k+1, i => ∃ j, i ≠ j ∧ 0 < T i j ∧ ExitWalk T q k j

/-- The shortest successful walk from i takes exactly r holds. -/
def ShortestExit (T : ι → ι → ℝ) (q : ι → ℝ) (i : ι) (r : ℕ) : Prop :=
  0 < r ∧ ExitWalk T q (r-1) i ∧ ∀ k < r-1, ¬ExitWalk T q k i

lemma ShortestExit.unique {i : ι} {r s : ℕ}
    (hr : ShortestExit T q i r) (hs : ShortestExit T q i s) : r = s := by
  obtain ⟨hr, hw, hn⟩ := hr
  obtain ⟨hs, hw', hn'⟩ := hs
  have : ¬s-1 < r-1 := fun h => hn _ h hw'
  have : ¬r-1 < s-1 := fun h => hn' _ h hw
  omega

variable [Fintype ι] {rs : List ℝ}

/-- The first possible nonzero prefix sees exactly the walks of that length. -/
theorem first_coefficient (hT : Metzler T) (hq : Nonneg q) (rs : List ℝ) (i : ι)
    (h : ∀ k < rs.length, ¬ExitWalk T q k i) :
    0 ≤ finalState T q rs i ∧
      (0 < finalState T q rs i ↔ ExitWalk T q rs.length i) := by
  induction rs generalizing i with
  | nil => exact ⟨hq i, Iff.rfl⟩
  | cons a rs ih =>
    rw [List.length_cons] at h
    obtain ⟨hi, hiff⟩ := ih i (fun k hk => h k (by omega))
    have hz : finalState T q rs i = 0 := le_antisymm
      (le_of_not_gt fun hp => h _ (Nat.lt_succ_self _) (hiff.mp hp)) hi
    have hn (j : ι) (hne : i ≠ j) (hp : 0 < T i j) :=
      ih j (fun k hk => fun hw => h (k+1) (by omega) ⟨j, hne, hp, hw⟩)
    have hterm (j : ι) : 0 ≤ T i j * finalState T q rs j := by
      by_cases he : i = j
      · subst j
        simp [hz]
      rcases (hT i j he).eq_or_lt with heq | hp
      · simp [← heq]
      exact mul_nonneg hp.le (hn j he hp).1
    rw [finalState, final_step, step, hz, mul_zero, add_zero, action, List.length_cons,
      ExitWalk]
    refine ⟨Finset.sum_nonneg fun j _ => hterm j, ?_, ?_⟩
    · intro hsum
      by_contra hnone
      apply hsum.ne'
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases he : i = j
      · subst j
        simp [hz]
      rcases (hT i j he).eq_or_lt with heq | hp
      · simp [← heq]
      have hno : ¬0 < finalState T q rs j :=
        fun hp' => hnone ⟨j, he, hp, (hn j he hp).2.mp hp'⟩
      rw [le_antisymm (le_of_not_gt hno) (hn j he hp).1, mul_zero]
    · rintro ⟨j, he, hp, hw⟩
      exact Finset.sum_pos' (fun k _ => hterm k)
        ⟨j, Finset.mem_univ _, mul_pos hp ((hn j he hp).2.mpr hw)⟩

lemma zero_before_exit (hT : Metzler T) (hq : Nonneg q) (rs : List ℝ) (i : ι)
    (h : ∀ k ≤ rs.length, ¬ExitWalk T q k i) : finalState T q rs i = 0 := by
  obtain ⟨hn, hw⟩ := first_coefficient hT hq rs i (fun k hk => h k hk.le)
  exact le_antisymm (le_of_not_gt fun hp => h _ le_rfl (hw.mp hp)) hn

private lemma transform_zero (T : ι → ι → ℝ) (q : ι → ℝ) (i : ι) (rs : List ℝ)
    (hp : ∀ a ∈ rs, 0 < a) (hz : ∀ ys : List ℝ, finalState T q ys i = 0) :
    transform T q rs 0 i = 0 := by
  induction rs generalizing q with
  | nil => rfl
  | cons a rs ih =>
    obtain ⟨ha, hp'⟩ := List.forall_mem_cons.mp hp
    have hq : q i = 0 := hz []
    simp only [transform_cons ha, hq, ih _ hp' (fun ys => hz (a :: ys))]
    simp

/-- The normalization of any feasible representation forces every state
to have a finite exit path. No connectivity assumption is required. -/
theorem shortest_exit_exists (hT : Metzler T) (hq : Nonneg q)
    (hexit : ∀ i, q i = -action T (fun _ => 1) i)
    (hinj : Function.Injective (action T)) (hv : Feasible T q rs) (i : ι) :
    ∃ r, ShortestExit T q i r := by
  classical
  have hw : ∃ k, ExitWalk T q k i := by
    by_contra hn
    have hz := transform_zero T q i rs hv.positive fun ys =>
      zero_before_exit hT hq ys i fun k _ h => hn ⟨k, h⟩
    unfold transform at hz
    rw [serial_zero hv.positive (weights_length T q i rs),
      weights_normalized hv hexit hinj] at hz
    exact one_ne_zero hz
  refine ⟨Nat.find hw + 1, Nat.succ_pos _, ?_, ?_⟩
  · simpa using Nat.find_spec hw
  · intro k hk he
    have := Nat.find_min' hw he
    omega

private lemma zero_extend (T : ι → ι → ℝ) (q : ι → ℝ)
    (rs ys : List ℝ) (hz : finalState T q rs = 0) : finalState T q (rs ++ ys) = 0 := by
  induction rs generalizing q with
  | nil =>
    change q = 0 at hz
    subst q
    rw [List.nil_append]
    induction ys with
    | nil => rfl
    | cons a ys ih =>
      have he : step T a 0 = 0 := by
        funext i
        simp [step, action]
      rw [finalState, he, ih]
  | cons a rs ih => exact ih _ hz

/-- Every annihilating list is long enough to reach each exit. -/
theorem ShortestExit.le_length (hT : Metzler T) (hq : Nonneg q)
    {i : ι} {r : ℕ} (hr : ShortestExit T q i r) (hz : finalState T q rs = 0) :
    r ≤ rs.length := by
  by_contra! h
  let ys := List.replicate (r-1-rs.length) (0 : ℝ)
  have hl : (rs ++ ys).length = r-1 := by
    simp only [ys, List.length_append, List.length_replicate]
    omega
  have ha := first_coefficient hT hq (rs ++ ys) i (hl.symm ▸ hr.2.2)
  rw [hl, zero_extend T q rs ys hz] at ha
  exact (lt_irrefl (0 : ℝ)) (ha.2.mpr hr.2.1)

private lemma alt_after_zeros {i : ι} {s : Bool} {k t : ℕ}
    (ha : Alt s k (coeff T q i rs)) (ht : t ≤ rs.length)
    (hz : ∀ ys : List ℝ, ys.length < t → finalState T q ys i = 0) :
    k + t ≤ rs.length := by
  induction t generalizing rs q with
  | zero => simpa [coeff_length] using ha.length_le
  | succ t ih =>
    cases rs with
    | nil => simp at ht
    | cons a rs =>
      have he : q i = 0 := hz [] (Nat.succ_pos _)
      rw [coeff] at ha
      have ha' := ha.drop (by cases s <;> simp [sign, he])
      have hb := ih ha' (by simpa using ht) (fun ys hy => hz (a :: ys) (by simpa using hy))
      simp only [List.length_cons]
      omega

/-- The same row budget satisfies both bounds, so their minimum can be
taken before summing over the coordinates. -/
theorem budget_row_min (hT : Metzler T) (hq : Nonneg q) (hz : finalState T q rs = 0)
    {i : ι} {r : ℕ} (hr : ShortestExit T q i r) :
    budget (coeff T q i rs) ≤ min (runs false (coeff T q i rs)) ((rs.length - r)/2) := by
  refine le_min (budget_bounds _).1 ?_
  rcases budget_spec (coeff T q i rs) with he | ha
  · rw [he]
    exact Nat.zero_le _
  have hl := hr.le_length hT hq hz
  have hb := alt_after_zeros (t := r-1) ha (by omega)
    (fun ys hy => zero_before_exit hT hq ys i fun k hk => hr.2.2 k (by omega))
  omega

end Coxian.Greedy
