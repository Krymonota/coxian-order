module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# A finite contact budget for a greedy Coxian step

A row is the list of coefficients along the remaining true rates, with
the terminal zero implicit. An extra step updates it by an upper
bidiagonal map. A row is charged only when its positive first entry
becomes zero and the next coefficient of the updated row is nonnegative.

The key is an odd alternating subsequence starting and ending positively.
Every contact spends one such pair. No perturbation, asymptotics or
generic nonvanishing hypothesis is needed.
-/

@[expose] public noncomputable section

namespace Coxian.Greedy
open scoped Classical

/-- A requested strict sign. Equality to zero satisfies neither sign. -/
def sign (positive : Bool) (x : ℝ) : Prop := if positive then 0 < x else x < 0

/-- There is a subsequence of n strictly alternating entries, starting with sign s. -/
inductive Alt : Bool → ℕ → List ℝ → Prop where
  | empty (s : Bool) (xs : List ℝ) : Alt s 0 xs
  | skip {s n x xs} : Alt s n xs → Alt s n (x :: xs)
  | take {s n x xs} : sign s x → Alt (!s) n xs → Alt s (n+1) (x :: xs)

lemma Alt.drop {s : Bool} {n : ℕ} {x : ℝ} {xs : List ℝ}
    (h : Alt s n (x :: xs)) (hx : ¬sign s x) : Alt s n xs := by
  cases h with
  | empty => exact .empty _ _
  | skip ht => exact ht
  | take hp _ => exact False.elim (hx hp)

lemma Alt.length_le {s : Bool} {n : ℕ} {xs : List ℝ} (h : Alt s n xs) :
    n ≤ xs.length := by
  induction h with
  | empty => exact Nat.zero_le _
  | skip _ ih => simp only [List.length_cons]; omega
  | take _ _ ih => simp only [List.length_cons]; omega

/-- Updating by the differences x−λⱼ. The terminal coefficient is zero. -/
def advance : List ℝ → List ℝ → List ℝ
  | [], _ => []
  | _, [] => []
  | c :: cs, u :: us => (us.headD 0 + c*u) :: advance cs us

lemma sign_source {s : Bool} {x y c : ℝ} (hc : 0 ≤ c)
    (h : sign s (y+c*x)) (hx : ¬sign s x) : sign s y := by
  cases s <;> simp [sign] at *
  · linarith [mul_nonneg hc hx]
  · linarith [mul_nonpos_of_nonneg_of_nonpos hc hx]

lemma opposite {s : Bool} {x : ℝ} (h : sign s x) : ¬sign (!s) x := by
  cases s <;> simp [sign] at * <;> linarith

/-- An alternating subsequence of the output lifts to one of the input.
If the current sign has to come from the right neighbor, the following
opposite sign cannot take that same neighbor a second time. -/
theorem Alt.pullback {s : Bool} {n : ℕ} {cs xs : List ℝ}
    (h : Alt s n (advance cs xs)) (hc : ∀ c ∈ cs, 0 ≤ c) : Alt s n xs := by
  induction xs generalizing s n cs with
  | nil =>
    cases cs <;> simpa [advance] using h
  | cons x xs ih =>
    cases cs with
    | nil =>
      simp only [advance] at h
      cases h
      exact .empty _ _
    | cons c cs =>
      have hc0 := hc c (by simp)
      have hcs : ∀ b ∈ cs, 0 ≤ b := fun b hb => hc b (by simp [hb])
      rw [advance] at h
      cases h with
      | empty => exact .empty _ _
      | skip ht => exact .skip (ih ht hcs)
      | take hp ht =>
        have ht' := ih ht hcs
        by_cases hx : sign s x
        · exact .take hx ht'
        have hy := sign_source hc0 hp hx
        cases xs with
        | nil => cases s <;> simp [sign] at hy
        | cons y ys =>
          have hy' : sign s y := hy
          exact .skip (.take hy' (ht'.drop (opposite hy')))

/-- Count negative runs after deleting zeros. The bit records whether
the preceding nonzero value was negative. -/
def runs (prevNeg : Bool) : List ℝ → ℕ
  | [] => 0
  | x :: xs =>
    if x < 0 then (if prevNeg then 0 else 1) + runs true xs
    else if 0 < x then runs false xs
    else runs prevNeg xs

lemma runs_gap (xs : List ℝ) :
    runs true xs ≤ runs false xs ∧ runs false xs ≤ runs true xs + 1 := by
  induction xs with
  | nil => simp [runs]
  | cons x xs ih =>
    by_cases hn : x < 0
    · simp [runs, hn]; omega
    by_cases hp : 0 < x
    · simp [runs, hn, hp]
    simpa [runs, hn, hp] using ih

lemma runs_le_cons (p : Bool) (x : ℝ) (xs : List ℝ) :
    runs p xs ≤ runs p (x :: xs) := by
  have := runs_gap xs
  cases p <;> by_cases hn : x < 0 <;> by_cases hp : 0 < x <;>
    simp [runs, hn, hp] <;> omega

lemma Alt.runs_bound {s : Bool} {n : ℕ} {xs : List ℝ} (h : Alt s n xs) :
    n ≤ if s then 2 * runs true xs + 1 else 2 * runs false xs := by
  induction h with
  | empty => exact Nat.zero_le _
  | @skip s n x xs _ ih =>
    have h₁ := runs_le_cons true x xs
    have h₂ := runs_le_cons false x xs
    cases s <;> simp at * <;> omega
  | @take s n x xs hp _ ih =>
    cases s with
    | false =>
      have hn : x < 0 := hp
      simp [runs, hn] at *
      omega
    | true =>
      have hpos : 0 < x := hp
      simp [runs, hpos, not_lt.mpr hpos.le] at *
      omega

/-- Maximum number of negative visits in a subsequence (+−)ᵏ+.
The empty witness is allowed for k=0, including on an identically zero row. -/
def budget (xs : List ℝ) : ℕ :=
  Nat.findGreatest (fun k => k = 0 ∨ Alt true (2*k+1) xs) xs.length

lemma budget_spec (xs : List ℝ) :
    budget xs = 0 ∨ Alt true (2*budget xs+1) xs := by
  exact Nat.findGreatest_spec (P := fun k => k = 0 ∨ Alt true (2*k+1) xs)
    (Nat.zero_le xs.length) (.inl rfl)

lemma Alt.le_budget {xs : List ℝ} {k : ℕ} (h : Alt true (2*k+1) xs) :
    k ≤ budget xs := by
  have := h.length_le
  exact Nat.le_findGreatest (P := fun j => j = 0 ∨ Alt true (2*j+1) xs)
    (by omega) (.inr h)

theorem budget_bounds (xs : List ℝ) :
    budget xs ≤ runs false xs ∧ budget xs ≤ (xs.length-1)/2 := by
  rcases budget_spec xs with h | h
  · simp [h]
  have hlen := h.length_le
  have hr := h.runs_bound
  have := runs_gap xs
  simp only [ite_true] at hr
  omega

lemma budget_tail (x : ℝ) (xs : List ℝ) : budget xs ≤ budget (x :: xs) := by
  rcases budget_spec xs with h | h
  · exact h ▸ Nat.zero_le _
  exact Alt.le_budget (.skip h)

theorem budget_advance {cs : List ℝ} (hc : ∀ c ∈ cs, 0 ≤ c) (xs : List ℝ) :
    budget (advance cs xs) ≤ budget xs := by
  rcases budget_spec (advance cs xs) with h | h
  · rw [h]; exact Nat.zero_le _
  exact (h.pullback hc).le_budget

lemma alt_head_positive {xs : List ℝ} (hp : 0 < xs.headD 0) : Alt true 1 xs := by
  cases xs with
  | nil => simp at hp
  | cons x xs => exact .take hp (.empty _ _)

/-- A genuine contact costs one unit of budget. The local sign of
the next true update is the only post-contact condition. -/
theorem contact_cost {cs xs : List ℝ} (hlen : cs.length = xs.length)
    (hc : ∀ c ∈ cs, 0 < c) (hx : 0 < xs.headD 0)
    (hzero : (advance cs xs).headD 0 = 0)
    (hnext : 0 ≤ (advance cs xs).tail.headD 0) :
    budget (advance cs xs) + 1 ≤ budget xs := by
  cases xs with
  | nil => simp at hx
  | cons x xs =>
    cases cs with
    | nil => simp at hlen
    | cons c cs =>
      have hc0 := hc c (by simp)
      have hcs : ∀ b ∈ cs, 0 < b := fun b hb => hc b (by simp [hb])
      simp only [advance, List.headD_cons, List.tail_cons] at hx hzero hnext
      have hy : xs.headD 0 < 0 := by linarith [mul_pos hc0 hx]
      cases xs with
      | nil => simp at hy
      | cons y ys =>
        simp only [List.headD_cons] at hy hzero
        have hthird : 0 < ys.headD 0 := by
          cases cs with
          | nil => simp at hlen
          | cons b bs =>
            have hb := hcs b (by simp)
            simp only [advance, List.headD_cons] at hnext
            linarith [mul_neg_of_pos_of_neg hb hy]
        let k := budget (advance (c :: cs) (x :: y :: ys))
        have htail : Alt true (2*k+1) ys := by
          rcases budget_spec (advance (c :: cs) (x :: y :: ys)) with h | h
          · change k = 0 at h
            rw [h]
            exact alt_head_positive hthird
          change Alt true (2*k+1) (advance (c :: cs) (x :: y :: ys)) at h
          rw [advance, List.headD_cons, hzero] at h
          have h' := h.drop (by simp [sign])
          have h'' := h'.pullback (fun b hb => (hcs b hb).le)
          exact h''.drop (by simp [sign, not_lt.mpr hy.le])
        have hall : Alt true ((2*k+1)+1+1) (x :: y :: ys) :=
          .take hx (.take hy htail)
        have he : 2*k+1+1+1 = 2*(k+1)+1 := by omega
        rw [he] at hall
        exact hall.le_budget

end Coxian.Greedy
