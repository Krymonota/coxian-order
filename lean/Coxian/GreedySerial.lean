module

public import Coxian.GreedyPH

/-!
# Common serial representation on the nonnegative Laplace axis

A maximum principle proves uniqueness at every positive argument. At
zero we assume injectivity of the transient matrix itself. The main
theorem combines the common-list bound with the normalized weights
and the unique resolvent identity for every starting state.
-/

@[expose] public noncomputable section

namespace Coxian.Greedy

variable {ι : Type*} [Fintype ι]
variable {T : ι → ι → ℝ} {q : ι → ℝ} {rs : List ℝ} {s : ℝ}

/-- At a positive maximum, off-diagonal nonnegativity and nonpositive
row sums force Ty ≤ 0 in that coordinate. -/
lemma maximum_principle (hT : Metzler T)
    (hrows : ∀ i, action T (fun _ => 1) i ≤ 0) (hs : 0 < s)
    (y : ι → ℝ) (hy : ∀ i, s * y i ≤ action T y i) : ∀ j, y j ≤ 0 := by
  intro j
  obtain ⟨i, _, hmax⟩ :=
    Finset.exists_max_image (Finset.univ : Finset ι) y ⟨j, Finset.mem_univ _⟩
  by_contra! hpos
  have hi := lt_of_lt_of_le hpos (hmax j (Finset.mem_univ _))
  have hcmp : action T y i ≤ action T (fun _ => 1) i * y i := by
    unfold action
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum ?_
    intro k hk
    by_cases h : i = k
    · subst k
      simp
    simpa using mul_le_mul_of_nonneg_left (hmax k hk) (hT i k h)
  exact (not_lt.mpr ((hy i).trans
    (hcmp.trans (mul_nonpos_of_nonpos_of_nonneg (hrows i) hi.le)))) (mul_pos hs hi)

/-- Uniqueness of the vector solution at every s ≥ 0. -/
theorem resolvent_unique (hT : Metzler T)
    (hrows : ∀ i, action T (fun _ => 1) i ≤ 0)
    (hinj : Function.Injective (action T)) (hs : 0 ≤ s)
    {u v : ι → ℝ} (hu : ∀ i, s * u i - action T u i = q i)
    (hv : ∀ i, s * v i - action T v i = q i) : u = v := by
  rcases hs.eq_or_lt with he | hp
  · subst s
    apply hinj
    funext i
    linarith [hu i, hv i]
  have cmp (a b : ι → ℝ) (ha : ∀ i, s * a i - action T a i = q i)
      (hb : ∀ i, s * b i - action T b i = q i) : ∀ i, a i ≤ b i := by
    have hdiff : ∀ i, s * (a i - b i) ≤ action T (fun j => a j - b j) i := by
      intro i
      have hact : action T (fun j => a j - b j) i = action T a i - action T b i := by
        simp [action, mul_sub, Finset.sum_sub_distrib]
      rw [hact]
      linarith [ha i, hb i]
    exact fun i => sub_nonpos.mp (maximum_principle hT hrows hp _ hdiff i)
  exact funext fun i => le_antisymm (cmp u v hu hv i) (cmp v u hv hu i)

/-- The same positive sorted rate list realizes the resolvent for all
starting coordinates. Each row has nonnegative weights summing to one.
The statement includes both original length bounds. -/
theorem common_serial (hT : Metzler T) (hq : Nonneg q)
    (hexit : ∀ i, q i = -action T (fun _ => 1) i)
    (hinj : Function.Injective (action T))
    (hp : ∀ a ∈ rs, 0 < a) (hs : rs.Pairwise (· ≥ ·))
    (hz : finalState T q rs = 0) :
    ∃ (out : List ℝ) (P : ι → List ℝ),
      (∀ a ∈ out, 0 < a) ∧ out.Pairwise (· ≥ ·) ∧ rs.Sublist out ∧
      out.length ≤ rs.length + ∑ i, runs false (coeff T q i rs) ∧
      out.length ≤ rs.length + Fintype.card ι * ((rs.length-1)/2) ∧
      (∀ i, (P i).length = out.length ∧ (∀ p ∈ P i, 0 ≤ p) ∧ (P i).sum = 1) ∧
      ∀ s : ℝ, 0 ≤ s → ∀ u : ι → ℝ,
        (∀ i, s * u i - action T u i = q i) ↔
         u = fun i => serial s out (P i) := by
  obtain ⟨out, hv, hsort, hsub, hrun, hdim⟩ := common_list hT hq hp hs hz
  have hrows : ∀ i, action T (fun _ => 1) i ≤ 0 := by
    intro i
    linarith [hq i, hexit i]
  refine ⟨out, fun i => weights T q i out, hv.positive, hsort, hsub, hrun, hdim,
    fun i => ⟨weights_length T q i out, weights_nonneg hv i,
      weights_normalized hv hexit hinj i⟩, ?_⟩
  intro s harg u
  change (∀ i, s * u i - action T u i = q i) ↔ u = transform T q out s
  constructor
  · exact fun hu => resolvent_unique hT hrows hinj harg hu (transform_solves hv harg)
  · rintro rfl
    exact transform_solves hv harg

end Coxian.Greedy
