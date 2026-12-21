import Target
import Mathlib

private theorem scalarGuessBound (x y b v : ℝ)
    (hx : 0 ≤ x) (hx₁ : x ≤ 1) (hy : 0 ≤ y) (hy₁ : y ≤ 1)
    (hb : 0 ≤ b) (hb₁ : b ≤ 1) (hv : 0 ≤ v) (hv₁ : v ≤ 1/4)
    (h : (4*v)^2 ≤ b^2*(1-x^2)*(1-y^2)) :
    (1+x)*(2-b+b*y)/8 ≤ tt_optimalGuess v := by
  let z := 1 - b + b*y
  have hz : 0 ≤ z := by dsimp [z]; nlinarith [mul_nonneg hb hy]
  have hz₁ : z ≤ 1 := by dsimp [z]; nlinarith [mul_nonneg hb (sub_nonneg.mpr hy₁)]
  have xgap : 0 ≤ 1 - x^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hx₁) hx]
  have zgap : 0 ≤ 1 - z^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hz₁) hz]
  have absorb : b^2 * (1-y^2) ≤ 1-z^2 := by
    have nonneg : 0 ≤ 2*b*(1-b)*(1-y) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hb) (sub_nonneg.mpr hb₁))
        (sub_nonneg.mpr hy₁)
    dsimp [z]
    nlinarith only [nonneg]
  have h' : (4*v)^2 ≤ (1-x^2)*(1-z^2) := by
    apply h.trans
    calc
      _ = (1-x^2) * (b^2 * (1-y^2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left absorb xgap
  have avg_nonneg : 0 ≤ 1 - (x^2+z^2)/2 := by linarith
  have avg_square : (1-x^2)*(1-z^2) ≤ (1-(x^2+z^2)/2)^2 := by
    nlinarith only [sq_nonneg (x^2-z^2)]
  have av : 4*v ≤ 1-(x^2+z^2)/2 :=
    (sq_le_sq₀ (by linarith) avg_nonneg).mp (h'.trans avg_square)
  have radicand : 0 ≤ 1-4*v := by linarith
  let s := Real.sqrt (1-4*v)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s^2 = 1-4*v := Real.sq_sqrt radicand
  have product : x*z ≤ s^2 := by nlinarith only [av, hs_sq, sq_nonneg (x-z)]
  have sum_square : (x+z)^2 ≤ (2*s)^2 := by nlinarith only [av, hs_sq, sq_nonneg (x-z)]
  have sum_le : x+z ≤ 2*s :=
    (sq_le_sq₀ (add_nonneg hx hz) (by positivity)).mp sum_square
  rw [show 2-b+b*y = 1+z by dsimp [z]; ring]
  change (1+x)*(1+z)/8 ≤ (1+s)^2/8
  nlinarith only [product, sum_le]

private theorem scalarGuessAttained (v : ℝ) (hv : 0 ≤ v) (hv₁ : v ≤ 1/4) :
    ∃ x y b : ℝ, 0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ y ∧ y ≤ 1 ∧ 0 ≤ b ∧ b ≤ 1 ∧
      (4*v)^2 = b^2*(1-x^2)*(1-y^2) ∧
      (1+x)*(2-b+b*y)/8 = tt_optimalGuess v := by
  let s := Real.sqrt (1-4*v)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s^2 = 1-4*v := Real.sq_sqrt (by linarith)
  have hs₁ : s ≤ 1 := by nlinarith
  refine ⟨s, s, 1, hs, hs₁, hs, hs₁, zero_le_one, le_rfl, ?_, ?_⟩
  · rw [hs_sq]
    ring
  · change (1+s)*(2-1+1*s)/8 = (1+s)^2/8
    ring

theorem wishpool_solution : wishpool_target_prop := ⟨scalarGuessBound, scalarGuessAttained⟩
