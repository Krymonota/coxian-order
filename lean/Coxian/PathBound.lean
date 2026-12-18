module

public import Coxian.ExitPaths

/-!
# The two simultaneous length bounds with exit paths

If any shortest successful walk takes n holds, each distance from
1 through n occurs once. Summing the row budgets in reverse order
then gives the smaller quadratic bound.
-/

@[expose] public noncomputable section

namespace Coxian.Greedy
open scoped Classical

variable {ι : Type*} {T : ι → ι → ℝ} {q : ι → ℝ}

/-- The suffix of a shortest walk is itself shortest. -/
lemma ShortestExit.suffix {i : ι} {r : ℕ} (hr : ShortestExit T q i (r+2)) :
    ∃ j, ShortestExit T q j (r+1) := by
  obtain ⟨_, hw, hn⟩ := hr
  change ExitWalk T q (r+1) i at hw
  obtain ⟨j, he, hp, hw'⟩ := hw
  refine ⟨j, Nat.succ_pos _, hw', ?_⟩
  intro k hk hk'
  exact hn (k+1) (by omega) ⟨j, he, hp, hk'⟩

lemma ShortestExit.layers {i : ι} {r : ℕ} (hr : ShortestExit T q i r)
    {k : ℕ} (hk : 0 < k) (hle : k ≤ r) : ∃ j, ShortestExit T q j k := by
  induction r generalizing i with
  | zero => omega
  | succ r ih =>
    rcases hle.eq_or_lt with he | hl
    · exact ⟨i, he.symm ▸ hr⟩
    cases r with
    | zero => omega
    | succ r =>
      obtain ⟨j, hj⟩ := hr.suffix
      exact ih hj (by omega)

/-- Pairing consecutive summands evaluates the path bound for every n. -/
lemma sum_half (n : ℕ) :
    n + (∑ k ∈ Finset.range n, k / 2) = (n+1)^2/4 := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih _ =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ,
      show (n+2+1)^2 = (n+1)^2 + 4*(n+2) by ring]
    omega

variable [Fintype ι] {rs : List ℝ}

/-- When all n distances occur there is one state at each distance.
Index the states by the number of remaining positions in a row. -/
theorem sum_full_path (r : ι → ℕ) (hr : ∀ i, ShortestExit T q i (r i))
    {i : ι} (hi : r i = Fintype.card ι) :
    Fintype.card ι + (∑ j, (Fintype.card ι - r j)/2) =
      (Fintype.card ι + 1)^2/4 := by
  let n := Fintype.card ι
  have hw (k : ℕ) (hk : k < n) : ∃ j, r j = n-k := by
    obtain ⟨j, hj⟩ := (hr i).layers (k := n-k) (by omega) (by simpa only [hi] using (Nat.sub_le n k))
    exact ⟨j, (hr j).unique hj⟩
  let f : ℕ → ι := fun k => if h : k < n then Classical.choose (hw k h) else i
  have hf (k : ℕ) (hk : k ∈ Finset.range n) : r (f k) = n-k := by
    have hl := Finset.mem_range.mp hk
    simpa only [f, dite_eq_left hl] using Classical.choose_spec (hw k hl)
  have hinj : Set.InjOn f (↑(Finset.range n)) := by
    intro a ha b hb he
    have ea := hf a ha
    have eb := hf b hb
    have ha' := Finset.mem_range.mp ha
    have hb' := Finset.mem_range.mp hb
    rw [he] at ea
    omega
  have hall : (Finset.range n).image f = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  refine Eq.trans ?_ (sum_half n)
  apply congrArg (n + ·)
  rw [← hall, Finset.sum_image hinj]
  refine Finset.sum_congr rfl ?_
  intro k hk
  change (n - r (f k))/2 = k/2
  rw [hf k hk]
  have := Finset.mem_range.mp hk
  omega

/-- A common probability representation with the sum of row minima.
A length-n annihilator gives the stronger quadratic estimate whenever
one state needs at least n holds to reach absorption. -/
theorem common_serial_paths (hT : Metzler T) (hq : Nonneg q)
    (hexit : ∀ i, q i = -action T (fun _ => 1) i)
    (hinj : Function.Injective (action T))
    (hp : ∀ a ∈ rs, 0 < a) (hs : rs.Pairwise (· ≥ ·))
    (hz : finalState T q rs = 0) :
    ∃ (out : List ℝ) (P : ι → List ℝ) (r : ι → ℕ),
      (∀ a ∈ out, 0 < a) ∧ out.Pairwise (· ≥ ·) ∧ rs.Sublist out ∧
      (∀ i, ShortestExit T q i (r i) ∧ r i ≤ rs.length) ∧
      out.length ≤ rs.length +
        ∑ i, min (runs false (coeff T q i rs)) ((rs.length - r i)/2) ∧
      out.length ≤ rs.length + Fintype.card ι * ((rs.length-1)/2) ∧
      (rs.length = Fintype.card ι → ∀ i, (∀ k, k+1 < Fintype.card ι →
        ¬ExitWalk T q k i) → out.length ≤ (Fintype.card ι + 1)^2/4) ∧
      (∀ i, (P i).length = out.length ∧ (∀ p ∈ P i, 0 ≤ p) ∧ (P i).sum = 1) ∧
      ∀ s : ℝ, 0 ≤ s → ∀ u : ι → ℝ,
        (∀ i, s * u i - action T u i = q i) ↔
         u = fun i => serial s out (P i) := by
  obtain ⟨xs, hx, hsub, hlen⟩ := greedy_unsorted hT hq hp hs hz
  let out := xs.insertionSort (· ≥ ·)
  have hv : Feasible T q out := feasible_sort hx
  have hb : out.length ≤ fuel T q rs := (List.perm_insertionSort (· ≥ ·) xs).length_eq.le.trans hlen
  have he := shortest_exit_exists hT hq hexit hinj hv
  let r := fun i => Classical.choose (he i)
  have hr : ∀ i, ShortestExit T q i (r i) := fun i => Classical.choose_spec (he i)
  have hl (i : ι) := (hr i).le_length hT hq hz
  have hrows : ∀ i, action T (fun _ => 1) i ≤ 0 := by
    intro i
    linarith [hq i, hexit i]
  refine ⟨out, fun i => weights T q i out, r, hv.positive, List.pairwise_insertionSort _ _,
    List.sublist_insertionSort hs hsub, fun i => ⟨hr i, hl i⟩, ?_,
    hb.trans (fuel_bounds T q rs).2, ?_,
    fun i => ⟨weights_length T q i out, weights_nonneg hv i,
      weights_normalized hv hexit hinj i⟩, ?_⟩
  · exact hb.trans (Nat.add_le_add_left
      (Finset.sum_le_sum fun i _ => budget_row_min hT hq hz (hr i)) _)
  · intro hn i hi
    have hrn : r i = Fintype.card ι := by
      have hh := hl i
      obtain ⟨hp', hw, _⟩ := hr i
      by_contra heq
      exact hi _ (by omega) hw
    rw [← sum_full_path r hr hrn]
    apply hb.trans
    unfold fuel
    rw [hn]
    refine Nat.add_le_add_left (Finset.sum_le_sum fun j _ => ?_) _
    have hj := (budget_row_min hT hq hz (hr j)).trans (min_le_right _ _)
    rwa [hn] at hj
  · intro s harg u
    change (∀ i, s * u i - action T u i = q i) ↔ u = transform T q out s
    constructor
    · exact fun hu => resolvent_unique hT hrows hinj harg hu (transform_solves hv harg)
    · rintro rfl
      exact transform_solves hv harg

end Coxian.Greedy
