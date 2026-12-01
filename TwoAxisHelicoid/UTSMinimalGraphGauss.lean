import TwoAxisHelicoid.MinimalGraphHessianCurvature

/-!
# The oscillation Heinz estimate for small-slope minimal graphs (UTS, Lemmas P0, K1, P)

Study: `audit/independent-annals-20261127/cm7-replacement-uts.md`, §3.2.

* `utsMgGrad f z = f_x + i f_y` is the Cartesian slope as a complex number and
  `utsMgGauss v = v / (1 + √(1 + |v|²))` is the stereographic slope map.
* **Lemma P0** (`uts_mg_gauss_value`): in the conformal disk of a minimal graph
  built by `minimal_graph_actual_conformal_disk` (finite Gauss value `‖G‖ ≤ 6`), a
  slope `‖∇u‖ ≤ 1/3` forces `G = utsMgGauss (∇u ∘ φ)`. The two halves are the probe
  receipts `uts-conformal-relation-2` and `uts-gauss-branch-2` of the study.
* **Lemma K1** (`uts_mg_gauss_lipschitz`): `utsMgGauss` is `1`-Lipschitz. (The study
  states the sharp constant `1/2`; the constant `1` has an elementary proof and only
  doubles the constants below.)
* **Lemma P** (`uts_mg_oscillation_hessian`): a smooth minimal graph over `D_R(a)` with
  slope `≤ 1/3` whose slope oscillates by at most `δ` on `D_{R/2}(a)` has
  `|∂²_d u(a)| ≤ 1792 δ / R` for `‖d‖ ≤ 1`. The proof is the proof of
  `minimal_graph_disk_curvature_bound`, with the Cauchy estimate applied to the
  oscillation `δ` of the Gauss value instead of its bound `12`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Filter Metric Topology Complex
open scoped ContDiff Topology

/-- The Cartesian slope `f_x + i f_y` of a function on the plane. -/
def utsMgGrad (f : ℂ → ℝ) (z : ℂ) : ℂ := ⟨fderiv ℝ f z 1, fderiv ℝ f z I⟩

/-- The stereographic slope map `g(v) = v / (1 + √(1 + |v|²))`. -/
def utsMgGauss (v : ℂ) : ℂ := v / ((1 + Real.sqrt (1 + Complex.normSq v) : ℝ) : ℂ)

theorem uts_mg_grad_norm_sq (f : ℂ → ℝ) (z : ℂ) :
    ‖utsMgGrad f z‖ ^ 2 = fderiv ℝ f z 1 ^ 2 + fderiv ℝ f z I ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [utsMgGrad]
  ring

/-- **Lemma P0, chain rule half.** If the graph map composed with `φ` has the
finite-Gauss derivative at `w`, the slope `v` at `φ w` satisfies `v - v̄ g² = 2 g`. -/
theorem uts_mg_conformal_relation {u : ℂ → ℝ} {φ : ℂ → ℂ} {g w : ℂ}
    (hu : DifferentiableAt ℝ u (φ w)) (hφ : DifferentiableAt ℝ φ w)
    (hX : HasFDerivAt (euclideanGraph u ∘ φ) (nullRealDerivative (finiteGaussTriple g 1)) w) :
    utsMgGrad u (φ w) - (starRingEnd ℂ) (utsMgGrad u (φ w)) * g ^ 2 = 2 * g := by
  let D : Fin 3 → ℂ →L[ℝ] ℝ := ![reCLM, imCLM, fderiv ℝ u (φ w)]
  have hD : HasFDerivAt (euclideanGraph u) (ContinuousLinearMap.pi D) (φ w) := by
    apply hasFDerivAt_pi.mpr
    intro j
    fin_cases j
    · exact reCLM.hasFDerivAt
    · exact imCLM.hasFDerivAt
    · exact hu.hasFDerivAt
  have hcomp := hD.comp w hφ.hasFDerivAt
  have heq := hX.unique hcomp
  set P := fderiv ℝ φ w with hP
  have comp (e : ℂ) (j : Fin 3) :
      (e * finiteGaussTriple g 1 j).re = D j (P e) := by
    have h := congrArg (fun L : ℂ →L[ℝ] (Fin 3 → ℝ) => L e j) heq
    simpa using h
  have expand (z : ℂ) : fderiv ℝ u (φ w) z =
      z.re * fderiv ℝ u (φ w) 1 + z.im * fderiv ℝ u (φ w) I := by
    have hz : z = (z.re : ℂ) * 1 + (z.im : ℂ) * I := by
      apply Complex.ext <;> simp
    conv_lhs => rw [hz]
    rw [map_add]
    have h1 : fderiv ℝ u (φ w) ((z.re : ℂ) * 1) = z.re * fderiv ℝ u (φ w) 1 := by
      rw [show ((z.re : ℂ) * 1) = z.re • (1 : ℂ) by simp, map_smul, smul_eq_mul]
    have h2 : fderiv ℝ u (φ w) ((z.im : ℂ) * I) = z.im * fderiv ℝ u (φ w) I := by
      rw [show ((z.im : ℂ) * I) = z.im • I by simp, map_smul, smul_eq_mul]
    rw [h1, h2]
  have r1 := comp 1 0
  have i1 := comp 1 1
  have h1 := comp 1 2
  have rI := comp I 0
  have iI := comp I 1
  have hI := comp I 2
  simp only [D, finiteGaussTriple, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, reCLM_apply, imCLM_apply] at r1 i1 h1 rI iI hI
  rw [expand] at h1 hI
  rw [← r1, ← i1] at h1
  rw [← rI, ← iI] at hI
  simp only [Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im, Complex.I_re,
    Complex.I_im, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.div_re, Complex.div_im, sq] at h1 hI
  apply Complex.ext
  · simp only [utsMgGrad, Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.conj_re,
      Complex.conj_im, sq]
    norm_num at h1 ⊢
    nlinarith [h1]
  · simp only [utsMgGrad, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re,
      Complex.conj_im, sq]
    norm_num at hI ⊢
    nlinarith [hI]

/-- **Lemma P0, algebraic half.** A bounded root `‖G‖ ≤ 6` of `v - v̄ G² = 2 G` with
`‖v‖ ≤ 1/3` is the stereographic slope value: `|G| < 1` and `(1 + √(1+|v|²)) G = v`. -/
theorem uts_mg_gauss_branch {G v : ℂ}
    (relation : v - (starRingEnd ℂ) v * G ^ 2 = 2 * G)
    (bounded : ‖G‖ ≤ 6) (slope : ‖v‖ ≤ 1 / 3) :
    Complex.normSq G < 1 ∧
      ((1 + Real.sqrt (1 + Complex.normSq v) : ℝ) : ℂ) * G = v := by
  obtain ⟨n, hn⟩ : ∃ n : ℝ, Complex.normSq G = n := ⟨_, rfl⟩
  rw [hn]
  have hconj : (starRingEnd ℂ) v - v * (starRingEnd ℂ) G ^ 2 = 2 * (starRingEnd ℂ) G := by
    have h := congrArg (starRingEnd ℂ) relation
    simp only [map_sub, map_mul, map_pow, Complex.conj_conj, map_ofNat] at h
    exact h
  have hGG : G * (starRingEnd ℂ) G = (n : ℂ) := by
    rw [Complex.mul_conj, hn]
  have key0 : (1 + (n : ℂ)) * (v * (1 - (n : ℂ)) - 2 * G) = 0 := by
    linear_combination relation + G ^ 2 * hconj +
      (v * (G * (starRingEnd ℂ) G + (n : ℂ)) + 2 * G) * hGG
  have hn0 : 0 ≤ n := by
    rw [← hn]
    exact Complex.normSq_nonneg G
  have hpos : (1 + (n : ℂ)) ≠ 0 := by
    have hc : ((1 + n : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    simpa using hc
  have key : v * (1 - (n : ℂ)) = 2 * G := by
    have h := (mul_eq_zero.mp key0).resolve_left hpos
    linear_combination h
  have hsq : Complex.normSq v * (1 - n) ^ 2 = 4 * n := by
    have h := congrArg Complex.normSq key
    have e1 : (1 : ℂ) - (n : ℂ) = ((1 - n : ℝ) : ℂ) := by
      push_cast
      ring
    have e2 : Complex.normSq (2 : ℂ) = 4 := by
      rw [Complex.normSq_apply]
      norm_num
    rw [e1, map_mul, map_mul, Complex.normSq_ofReal, e2, hn] at h
    linear_combination h
  have hn36 : n ≤ 36 := by
    rw [← hn, Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg G]
  have hv9 : Complex.normSq v ≤ 1 / 9 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg v]
  have hy0 := Complex.normSq_nonneg v
  have small : n < 1 := by
    by_contra hge
    have hge' : 1 ≤ n := not_lt.mp hge
    nlinarith [mul_nonneg (sub_nonneg.2 hge') (sub_nonneg.2 hn36),
      mul_nonneg (sub_nonneg.2 hv9) (sq_nonneg (1 - n)), hsq]
  refine ⟨small, ?_⟩
  have h1n : (1 - n) ≠ 0 := by linarith
  have hs : 1 + Complex.normSq v = ((1 + n) / (1 - n)) ^ 2 := by
    rw [div_pow, eq_div_iff (pow_ne_zero 2 h1n)]
    linear_combination hsq
  have hsqrt : Real.sqrt (1 + Complex.normSq v) = (1 + n) / (1 - n) := by
    rw [hs]
    exact Real.sqrt_sq (div_nonneg (by linarith) (by linarith))
  have hG : G = v * (1 - (n : ℂ)) / 2 := by
    linear_combination (-1 / 2 : ℂ) * key
  have hc' : (1 : ℂ) - (n : ℂ) ≠ 0 := by
    have hc : ((1 - n : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1n
    simpa using hc
  rw [hsqrt]
  push_cast
  rw [hG]
  field_simp
  ring

theorem uts_mg_gauss_denom_pos (v : ℂ) : 0 < 1 + Real.sqrt (1 + Complex.normSq v) := by
  have := Real.sqrt_nonneg (1 + Complex.normSq v)
  linarith

/-- **Lemma P0.** The Gauss value is the stereographic slope value. -/
theorem uts_mg_gauss_value {G v : ℂ}
    (relation : v - (starRingEnd ℂ) v * G ^ 2 = 2 * G)
    (bounded : ‖G‖ ≤ 6) (slope : ‖v‖ ≤ 1 / 3) : G = utsMgGauss v := by
  have h := (uts_mg_gauss_branch relation bounded slope).2
  have hne : ((1 + Real.sqrt (1 + Complex.normSq v) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (uts_mg_gauss_denom_pos v).ne'
  unfold utsMgGauss
  rw [eq_div_iff hne, mul_comm]
  exact h

/-- `|√(1+|v|²) - √(1+|v'|²)| ≤ |v - v'|`. -/
theorem uts_mg_weight_lipschitz (v v' : ℂ) :
    |Real.sqrt (1 + Complex.normSq v) - Real.sqrt (1 + Complex.normSq v')| ≤ ‖v - v'‖ := by
  set W := Real.sqrt (1 + Complex.normSq v) with hW
  set W' := Real.sqrt (1 + Complex.normSq v') with hW'
  have nv : Complex.normSq v = ‖v‖ ^ 2 := Complex.normSq_eq_norm_sq v
  have nv' : Complex.normSq v' = ‖v'‖ ^ 2 := Complex.normSq_eq_norm_sq v'
  have W2 : W ^ 2 = 1 + ‖v‖ ^ 2 := by
    rw [hW, Real.sq_sqrt (by linarith [Complex.normSq_nonneg v]), nv]
  have W2' : W' ^ 2 = 1 + ‖v'‖ ^ 2 := by
    rw [hW', Real.sq_sqrt (by linarith [Complex.normSq_nonneg v']), nv']
  have W0 : 0 ≤ W := Real.sqrt_nonneg _
  have W0' : 0 ≤ W' := Real.sqrt_nonneg _
  have Wv : ‖v‖ ≤ W := by
    rw [hW]
    exact Real.le_sqrt_of_sq_le (by rw [nv]; linarith)
  have Wv' : ‖v'‖ ≤ W' := by
    rw [hW']
    exact Real.le_sqrt_of_sq_le (by rw [nv']; linarith)
  have W1 : 1 ≤ W := by
    rw [hW]
    exact Real.le_sqrt_of_sq_le (by linarith [Complex.normSq_nonneg v])
  have tri : |‖v‖ - ‖v'‖| ≤ ‖v - v'‖ := abs_norm_sub_norm_le v v'
  have hpos : 0 < W + W' := by linarith
  have prod : (W - W') * (W + W') = (‖v‖ - ‖v'‖) * (‖v‖ + ‖v'‖) := by
    linear_combination W2 - W2'
  have key : |W - W'| * (W + W') = |‖v‖ - ‖v'‖| * (‖v‖ + ‖v'‖) := by
    rw [← abs_of_pos hpos, ← abs_mul, prod, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ ‖v‖ + ‖v'‖)]
  have step : |W - W'| * (W + W') ≤ |‖v‖ - ‖v'‖| * (W + W') := by
    rw [key]
    exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  have h2 : |W - W'| ≤ |‖v‖ - ‖v'‖| := le_of_mul_le_mul_right step hpos
  linarith

/-- **Lemma K1** (constant `1`). The stereographic slope map is `1`-Lipschitz. -/
theorem uts_mg_gauss_lipschitz (v v' : ℂ) :
    ‖utsMgGauss v - utsMgGauss v'‖ ≤ ‖v - v'‖ := by
  set p := 1 + Real.sqrt (1 + Complex.normSq v) with hp
  set p' := 1 + Real.sqrt (1 + Complex.normSq v') with hp'
  have pp : 0 < p := uts_mg_gauss_denom_pos v
  have pp' : 0 < p' := uts_mg_gauss_denom_pos v'
  have p2 : 2 ≤ p := by
    have h1 : 1 ≤ Real.sqrt (1 + Complex.normSq v) :=
      Real.le_sqrt_of_sq_le (by linarith [Complex.normSq_nonneg v])
    linarith
  have vp' : ‖v'‖ ≤ p' := by
    have h : ‖v'‖ ≤ Real.sqrt (1 + Complex.normSq v') := by
      rw [Complex.normSq_eq_norm_sq]
      apply Real.le_sqrt_of_sq_le
      linarith
    linarith
  have hlip := uts_mg_weight_lipschitz v v'
  have pd : |p' - p| ≤ ‖v - v'‖ := by
    rw [hp, hp', abs_sub_comm]
    have e : 1 + Real.sqrt (1 + Complex.normSq v) - (1 + Real.sqrt (1 + Complex.normSq v')) =
        Real.sqrt (1 + Complex.normSq v) - Real.sqrt (1 + Complex.normSq v') := by ring
    rw [e]
    exact hlip
  have cp : ((p : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pp.ne'
  have cp' : ((p' : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pp'.ne'
  have expr : utsMgGauss v - utsMgGauss v' =
      ((v - v') * (p' : ℂ) + v' * ((p' - p : ℝ) : ℂ)) / ((p * p' : ℝ) : ℂ) := by
    unfold utsMgGauss
    rw [← hp, ← hp']
    push_cast
    field_simp
    ring
  rw [expr, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (mul_pos pp pp'),
    div_le_iff₀ (mul_pos pp pp')]
  calc ‖(v - v') * (p' : ℂ) + v' * ((p' - p : ℝ) : ℂ)‖
      ≤ ‖(v - v') * (p' : ℂ)‖ + ‖v' * ((p' - p : ℝ) : ℂ)‖ := norm_add_le _ _
    _ = ‖v - v'‖ * p' + ‖v'‖ * |p' - p| := by
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_of_pos pp']
    _ ≤ ‖v - v'‖ * p' + p' * ‖v - v'‖ :=
        add_le_add le_rfl (mul_le_mul vp' pd (abs_nonneg _) pp'.le)
    _ = 2 * ‖v - v'‖ * p' := by ring
    _ ≤ ‖v - v'‖ * (p * p') := by
        have h0 := norm_nonneg (v - v')
        nlinarith [mul_nonneg (mul_nonneg h0 pp'.le) (sub_nonneg.2 p2)]

/-- **Oscillation curvature estimate.** A smooth minimal graph over `D_R(a)` with slope
`≤ 1/3` whose slope oscillates by at most `δ` on `D_{R/2}(a)` has curvature scale at most
`256 δ / R` at `a`. -/
theorem uts_mg_oscillation_curvature {u : ℂ → ℝ} {a : ℂ} {R δ : ℝ} (Rp : 0 < R)
    (smooth : ∀ z ∈ ball a R, ContDiffAt ℝ ∞ u z)
    (minimal : ∀ z ∈ ball a R, MinimalGraphEquation u z)
    (slope : ∀ z ∈ ball a R, ‖utsMgGrad u z‖ ≤ 1 / 3)
    (osc : ∀ z ∈ ball a (R / 2), ‖utsMgGrad u z - utsMgGrad u a‖ ≤ δ) :
    chartCurvatureScale (euclideanGraph u) a ≤ 256 * δ / R := by
  obtain ⟨φ, G, center, analytic, data⟩ := minimal_graph_actual_conformal_disk Rp smooth minimal
  let X := euclideanGraph u ∘ φ
  have derivative (w : ℂ) (hw : w ∈ ball 0 (R / 64)) :
      HasFDerivAt X (nullRealDerivative (finiteGaussTriple (G w) 1)) w := (data w hw).2.2.2
  obtain ⟨sx, _, rx⟩ := actual_finite_gauss_primitive_regular isOpen_ball analytic derivative
  have origin : (0 : ℂ) ∈ ball 0 (R / 64) := mem_ball_self (by positivity)
  have target : φ 0 ∈ ball a R := by rw [center]; exact mem_ball_self Rp
  have graphData (w : ℂ) (hw : w ∈ ball a R) :
      ContDiffAt ℝ ∞ (euclideanGraph u) w ∧ Function.Injective (fderiv ℝ (euclideanGraph u) w) :=
    ⟨euclideanGraph_contDiffAt (smooth w hw),
      euclideanGraph_immersion ((smooth w hw).differentiableAt (by simp))⟩
  have transport := local_minimal_curvature_scale_of_change isOpen_ball isOpen_ball
    (fun w hw => ⟨(sx w hw).contDiffAt, (rx w hw).1⟩) graphData origin target
    (rx 0 origin).2
    ((euclideanGraph_zero_mean_curvature_iff ((smooth _ target).of_le (by norm_num))).mpr
      (minimal _ target))
    (X := X) (k := φ) (Eventually.of_forall (fun _ => rfl))
    ((data 0 origin).2.2.1.of_le (by norm_num))
  rw [center] at transport
  rw [← transport, local_actual_finite_gauss_curvature isOpen_ball analytic derivative origin]
  -- the Gauss value is the stereographic slope value
  have half : ball a (R / 2) ⊆ ball a R := ball_subset_ball (by linarith)
  have value (w : ℂ) (hw : w ∈ ball 0 (R / 64)) : G w = utsMgGauss (utsMgGrad u (φ w)) := by
    have inside : φ w ∈ ball a R := half (data w hw).1
    have rel := uts_mg_conformal_relation ((smooth _ inside).differentiableAt (by simp))
      ((data w hw).2.2.1.differentiableAt (by simp)) (data w hw).2.2.2
    exact uts_mg_gauss_value rel (data w hw).2.1 (slope _ inside)
  have bound : ‖deriv G 0‖ ≤ δ / (R / 64) := Complex.norm_deriv_le_div_of_mapsTo_ball
    analytic.differentiableOn (fun w hw => by
      apply mem_closedBall.mpr
      rw [dist_eq_norm, value w hw, value 0 origin, center]
      exact (uts_mg_gauss_lipschitz _ _).trans (osc _ (data w hw).1))
    (by positivity)
  calc
    _ ≤ 4 * ‖deriv G 0‖ := div_le_self (by positivity) (by nlinarith [normSq_nonneg (G 0)])
    _ ≤ 4 * (δ / (R / 64)) := mul_le_mul_of_nonneg_left bound (by norm_num)
    _ = 256 * δ / R := by ring

/-- **Lemma P (oscillation Heinz estimate).** A smooth minimal graph over `D_R(a)` with
slope `≤ 1/3` whose slope oscillates by at most `δ` on `D_{R/2}(a)` has
`|∂²_d u(a)| ≤ 1792 δ / R` for `‖d‖ ≤ 1`. -/
theorem uts_mg_oscillation_hessian {u : ℂ → ℝ} {a : ℂ} {R δ : ℝ} (Rp : 0 < R)
    (smooth : ∀ z ∈ ball a R, ContDiffAt ℝ ∞ u z)
    (minimal : ∀ z ∈ ball a R, MinimalGraphEquation u z)
    (slope : ∀ z ∈ ball a R, ‖utsMgGrad u z‖ ≤ 1 / 3)
    (osc : ∀ z ∈ ball a (R / 2), ‖utsMgGrad u z - utsMgGrad u a‖ ≤ δ)
    {d : ℂ} (hd : ‖d‖ ≤ 1) :
    |fderiv ℝ (fun x => fderiv ℝ u x d) a d| ≤ 1792 * δ / R := by
  have center : a ∈ ball a R := mem_ball_self Rp
  have small : graphSlope u 1 a ^ 2 + graphSlope u I a ^ 2 ≤ 1 / 4 := by
    have h := slope a center
    have e := uts_mg_grad_norm_sq u a
    simp only [graphSlope]
    nlinarith [norm_nonneg (utsMgGrad u a)]
  have curv := uts_mg_oscillation_curvature Rp smooth minimal slope osc
  calc |fderiv ℝ (fun x => fderiv ℝ u x d) a d|
      ≤ 7 * chartCurvatureScale (euclideanGraph u) a :=
        minimal_graph_second_derivative_le_curvature ((smooth a center).of_le (by norm_num))
          (minimal a center) small hd
    _ ≤ 7 * (256 * δ / R) := mul_le_mul_of_nonneg_left curv (by norm_num)
    _ = 1792 * δ / R := by ring

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.uts_mg_conformal_relation
#print axioms TwoAxisHelicoid.uts_mg_gauss_branch
#print axioms TwoAxisHelicoid.uts_mg_gauss_value
#print axioms TwoAxisHelicoid.uts_mg_gauss_lipschitz
#print axioms TwoAxisHelicoid.uts_mg_oscillation_curvature
#print axioms TwoAxisHelicoid.uts_mg_oscillation_hessian
