import TwoAxisHelicoid.PaperChooseGraphConeSides

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Complex Topology
open scoped Topology ContDiff

/-- Geometric data on the original surface. The central region may widen
linearly with physical height. No Gauss or curvature bound is a field. -/
structure PhysicalTwistingConeData (M : Set E3) where
  threshold : ℝ
  param : Bool → ℂ → M
  height : Bool → ℂ → ℝ
  smooth : ∀ i z, threshold < z.re → ContDiffAt ℝ ∞ (height i) z
  graph : ∀ i z, threshold < z.re → WithLp.ofLp (param i z:E3) = logarithmicGraph (height i) z
  slope : ∀ i z, threshold < z.re → ‖fderiv ℝ (height i) z‖ ≤ ‖exp z‖
  turns : ∀ i, (∀ x : ℝ, threshold < x → StrictMono (fun t : ℝ => height i ⟨x,t⟩)) ∨
    (∀ x : ℝ, threshold < x → StrictAnti (fun t : ℝ => height i ⟨x,t⟩))
  intercept : ℝ
  aperture : ℝ
  aperture_nonneg : 0 ≤ aperture
  cover : ∀ᶠ x : M in cocompact M, intercept+aperture*|(x:E3) 2| < physicalHorizontalRadius x →
    ∃ i z, threshold < z.re ∧ param i z = x

theorem PhysicalTwistingConeData.slab_pair {M : Set E3} (d : PhysicalTwistingConeData M)
    (hM : IsEmbeddedMinimalPuncturedTorus M) : HasPhysicalTwistingGraphPair M := by
  refine ⟨d.threshold,d.param,d.height,d.smooth,d.graph,d.slope,d.turns,?_⟩
  intro B
  filter_upwards [d.cover,raw_slab_escapes_horizontal_radius hM B (d.intercept+d.aperture*B)] with x hx hr
  intro small
  exact hx ((add_le_add le_rfl (mul_le_mul_of_nonneg_left small d.aperture_nonneg)).trans_lt (hr small))

/-- The two graph signs are computed from continuity of the measured
imaginary height and the actual ambient normal. Only the eventual zero set
of the imaginary height, which the axis reflection provides, is used. -/
theorem PhysicalTwistingConeData.choose_normal_sides {M : Set E3} (d : PhysicalTwistingConeData M)
    {N : E3 → E3} (normal : IsGeometricUnitNormalField M N)
    (y : M → ℝ) (cy : ∀ᶠ x in cocompact M, ContinuousAt y x)
    (axis : ∀ᶠ x : M in cocompact M, y x=0 → (x:E3) ∈ x3Axis) :
    ∃ a b A B : ℝ, (a=1 ∨ a=(-1)) ∧ (b=1 ∨ b=(-1)) ∧ 0 ≤ A ∧ 0 ≤ B ∧
      ∀ᶠ x : M in cocompact M, 0 < a*y x → b*(N (x:E3)) 2 ≤ 0 →
        physicalHorizontalRadius x ≤ A+B*|(x:E3) 2| := by
  obtain ⟨K,kc,good⟩ := mem_cocompact.mp (cy.and axis)
  obtain ⟨t,ht,avoid⟩ := log_graph_avoids_compact_core kc d.threshold
  let D := {z : ℂ | t < z.re}
  have pc : IsPreconnected D := (convex_halfSpace_re_gt t).isPreconnected
  let A := max d.intercept (Real.exp t)
  let n := fun p : M => (N (p:E3)) 2
  have nx : Continuous n := (continuous_apply 2).comp ((PiLp.continuousLinearEquiv 2 ℝ
      (fun _ : Fin 3 => ℝ)).continuous.comp normal.continuous.domRestrict)
  have gp (i : Bool) (z : ℂ) (hz : z ∈ D) := d.graph i z (ht.trans_lt hz)
  have inside (i : Bool) (z : ℂ) (hz : z ∈ D) : d.param i z ∉ K :=
    avoid (d.param i) (d.height i) z hz (gp i z hz)
  have cj (i : Bool) (z : ℂ) (hz : z ∈ D) : ContinuousAt (d.param i) z :=
    log_graph_param_continuousAt (d.smooth i) (d.graph i) z (ht.trans_lt hz)
  have contY : ContinuousOn (y ∘ d.param false) D := fun z hz =>
    ((good (inside false z hz)).1.comp (cj false z hz)).continuousWithinAt
  have contN : ContinuousOn (n ∘ d.param true) D := fun z hz =>
    (nx.continuousAt.comp (cj true z hz)).continuousWithinAt
  have noY (z : ℂ) (hz : z ∈ D) (zero : y (d.param false z) = 0) : False := by
    obtain ⟨r,hr⟩ := (good (inside false z hz)).2 zero
    have rr := log_graph_physical_radius (gp false z hz)
    unfold physicalHorizontalRadius at rr
    rw [←hr] at rr
    change ‖(0:ℂ)‖ = Real.exp z.re at rr
    exact (Real.exp_pos z.re).ne' (by simpa using rr.symm)
  have noN (z : ℂ) (hz : z ∈ D) : n (d.param true z) ≠ 0 := by
    have lies : ∀ᶠ w in 𝓝 z, coordinateToEuclidean (logarithmicGraph (d.height true) w) ∈ M := by
      filter_upwards [continuous_re.continuousAt.eventually (lt_mem_nhds (ht.trans_lt hz))] with w hw
      rw [←d.graph true w hw]
      exact (d.param true w).property
    have nz := actual_log_graph_normal_vertical_ne_zero normal (d.smooth true z (ht.trans_lt hz)) lies
    rw [←gp true z hz] at nz
    exact nz
  have cone : ∀ᶠ x : M in cocompact M, A+d.aperture*|(x:E3) 2| < physicalHorizontalRadius x →
      ∃ i z, z ∈ D ∧ d.param i z=x := by
    filter_upwards [d.cover] with x covered
    intro far
    obtain ⟨i,z,hz,eq⟩ := covered ((add_le_add (le_max_left _ _) le_rfl).trans_lt far)
    have level : Real.exp t < physicalHorizontalRadius x := lt_of_le_of_lt
      ((le_max_right _ _).trans (le_add_of_nonneg_right (mul_nonneg d.aperture_nonneg (abs_nonneg _)))) far
    rw [←eq,log_graph_physical_radius (d.graph i z hz)] at level
    exact ⟨i,z,Real.exp_lt_exp.mp level,eq⟩
  obtain ⟨a,b,ap,bp,confinement⟩ := two_exterior_sheets_confine_wrong_sign pc d.param y n
    (fun x => (x:E3) 2) physicalHorizontalRadius contY contN noY noN (cocompact M) A d.aperture cone
  exact ⟨a,b,A,d.aperture,ap,bp,(Real.exp_pos t).le.trans (le_max_right _ _),d.aperture_nonneg,
    confinement⟩

end TwoAxisHelicoid.Paper
