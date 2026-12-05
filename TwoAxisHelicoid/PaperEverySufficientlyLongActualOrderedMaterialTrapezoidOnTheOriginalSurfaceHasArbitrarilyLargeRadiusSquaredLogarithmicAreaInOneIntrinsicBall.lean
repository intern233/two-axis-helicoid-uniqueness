import TwoAxisHelicoid.PaperStrictTurnOrderOnOneGenuinePolarGraphMakesItsMaterialParametrizationInjectiveOnEveryOpenLogarithmicRectangle
import TwoAxisHelicoid.PaperAConcreteIntrinsicBallAroundTheInnerMaterialAnchorOfASingleOriginalConicalMinimalGraphCarriesSuperQuadraticLogarithmicArea
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Metric Filter Topology Manifold Bundle MeasureTheory Matrix
open scoped Topology Manifold ContDiff ENNReal RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Integral.Measure
/-- A sufficiently long ordered material trapezoid of large prescribed slope has true area at least K times outer radius squared times the logarithm of the radius ratio. Its measuring ball is centered on the initial innermost turn and its radius is a universal multiple of the outer radius. -/
theorem arbitrarily_wide_ordered_logarithmic_trapezoids_force_arbitrarily_large_area_in_a_linear_intrinsic_ball_about_the_inner_material_anchor
    {K : ℝ} (kp : 0<K) : ∃M : ℝ,1≤M ∧ ∀ᶠ L : ℝ in atTop, ∀ (x₀ : ℝ) {δ : ℝ} (_d : 0<δ) {N : ℕ} (_n : 4≤(N:ℝ)),
    ∃ k : ℕ,∀ {s : PaperSurface} {y : s.carrier} {E : (Fin 3→ℝ)≃L[ℝ](Fin 3→ℝ)} {φ : ℂ→s.carrier} {u : ℂ→ℝ},
    let U := pstarSCU x₀ (x₀+L) (pstarSCSlope M) δ N k
    let R := Real.exp (x₀+L)
    ∀ (_orth : ∀v w,E v ⬝ᵥ E w=v ⬝ᵥ w)
    (_graph : ∀z∈U,E (s.position (φ z)-s.position y)=logarithmicGraph u z)
    (_smooth : SublinearSepMinimalGraph u U)
    (_ordered : ∀z∈U,z+logarithmicGraphStep∈U→ sublinearSepSeparation u z<0),
    ENNReal.ofReal (K*R^2*L) ≤ s.physicalRiemannianArea
      {q | riemannianEDistOf s.physicalInducedMetric (φ ⟨x₀,-Real.pi⟩) q<ENNReal.ofReal ((4*Real.exp 1+2)*R)} := by
  have pi0 := Real.pi_pos
  have ln2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  let c := 4*K/Real.log 2
  have cp : 0<c := div_pos (by positivity) ln2
  let M := c+1
  have m1 : 1≤M := by dsimp only [M];linarith only [cp]
  have cs : 2*c ≤ pstarSCSlope M := by dsimp only [pstarSCSlope,M];nlinarith only [Real.pi_gt_three,cp,mul_lt_mul_of_pos_right Real.pi_gt_three cp]
  have csp : 0<pstarSCSlope M := by linarith
  refine ⟨M,m1,?_⟩
  have growth : Tendsto (fun x:ℝ=>Real.exp (x/2)/x) atTop atTop := by simpa [div_eq_mul_inv,mul_comm] using (tendsto_exp_mul_div_rpow_atTop 1 (1/2) (by norm_num))
  filter_upwards [growth.eventually_gt_atTop (2*(c+1)),eventually_gt_atTop (2*Real.log 2),eventually_gt_atTop Real.pi] with L fast wide large
  intro x₀ δ d N n
  have lp := pi0.trans large
  have dp : 0<δ/4 := by positivity
  obtain ⟨k,hk⟩ := exists_nat_gt ((c*L+Real.pi)/(δ/4))
  have cover := (div_lt_iff₀ dp).mp hk
  refine ⟨k,?_⟩
  intro s y E φ u U R orth graph gm ordered
  let mid := x₀+L/2
  let S : Set ℂ := {z|x₀+L-Real.log 2<z.re ∧ z.re<x₀+L ∧ 0<z.im ∧ z.im<c*L}
  have rp := Real.exp_pos (x₀+L)
  have ray (x:ℝ)(hx:x∈Icc x₀ (x₀+L)) : (⟨x,-Real.pi⟩:ℂ)∈U := by
    simp only [U,pstarSCU,mem_iUnion,exists_prop]
    refine ⟨⟨x,-Real.pi⟩,?_,mem_ball_self d⟩
    exact ⟨hx.1,hx.2,by change -(2*Real.pi*N-2)≤ -Real.pi;nlinarith only [mul_le_mul_of_nonneg_right n pi0.le,Real.pi_gt_three],by change -Real.pi≤ -Real.pi+k*(δ/4);linarith only [mul_nonneg (Nat.cast_nonneg k) dp.le],by change -Real.pi≤pstarSCSlope M*(x-x₀);linarith only [mul_nonneg csp.le (sub_nonneg.mpr hx.1),pi0]⟩
  have strip (x θ:ℝ)(xl:mid≤x)(xu:x≤x₀+L)(θl: -Real.pi≤θ)(θu:θ≤c*L) : (⟨x,θ⟩:ℂ)∈U := by
    simp only [U,pstarSCU,mem_iUnion,exists_prop]
    refine ⟨⟨x,θ⟩,?_,mem_ball_self d⟩
    have xroom : L/2≤x-x₀ := by dsimp only [mid] at xl;linarith only [xl]
    exact ⟨by dsimp only [mid] at xl;linarith only [xl,lp], xu,by change -(2*Real.pi*N-2)≤θ;nlinarith only [θl,mul_le_mul_of_nonneg_right n pi0.le,Real.pi_gt_three],by change θ≤ -Real.pi+k*(δ/4);linarith only [cover,θu],by change θ≤pstarSCSlope M*(x-x₀);nlinarith only [θu,mul_le_mul_of_nonneg_right cs lp.le,mul_le_mul_of_nonneg_left xroom csp.le]⟩
  have inside : S⊆U := fun z hz=>strip _ _ (by dsimp only [mid];linarith only [hz.1,wide]) hz.2.1.le (by linarith only [hz.2.2.1,pi0]) hz.2.2.2.le
  have inj := a_strictly_ordered_material_logarithmic_graph_is_injective_on_every_open_rectangle_it_contains graph ordered inside
  have op : IsOpen S := (isOpen_lt continuous_const continuous_re).inter ((isOpen_lt continuous_re continuous_const).inter ((isOpen_lt continuous_const continuous_im).inter (isOpen_lt continuous_im continuous_const)))
  have arcs := radial_and_circular_travel_on_one_original_minimal_logarithmic_graph_have_linear_true_intrinsic_cost (pstarSCU_isOpen _ _ _ _ _ _) gm orth graph
  have dists (z:ℂ)(hz:z∈S) : riemannianEDistOf s.physicalInducedMetric (φ ⟨x₀,-Real.pi⟩) (φ z)<ENNReal.ofReal ((4*Real.exp 1+2)*R) := by
    obtain ⟨zl,zu,θl,θu⟩:=hz
    have a : x₀ ≤ mid := by dsimp only [mid];linarith only [lp]
    have b : mid≤z.re := by dsimp only [mid];linarith only [zl,wide]
    have endmid : mid≤x₀+L := b.trans zu.le
    have d1 := arcs.1 x₀ mid (-Real.pi) a (fun x hx=>ray x ⟨hx.1,hx.2.trans endmid⟩)
    have d2 := arcs.2 mid (-Real.pi) z.im (by linarith only [θl,pi0]) (fun θ ht=>strip _ _ le_rfl endmid ht.1 (ht.2.trans θu.le))
    have d3 := arcs.1 mid z.re z.im b (fun x hx=>strip _ _ hx.1 (hx.2.trans zu.le) (by linarith only [θl,pi0]) θu.le)
    have r1 : 2*Real.exp 1*(Real.exp mid-Real.exp x₀)≤2*Real.exp 1*R := mul_le_mul_of_nonneg_left ((sub_le_self _ (Real.exp_pos _).le).trans (Real.exp_le_exp.mpr endmid)) (by positivity)
    have r3 : 2*Real.exp 1*(Real.exp z.re-Real.exp mid)≤2*Real.exp 1*R := mul_le_mul_of_nonneg_left ((sub_le_self _ (Real.exp_pos _).le).trans (Real.exp_le_exp.mpr zu.le)) (by positivity)
    have r2 : 2*Real.exp mid*(z.im- -Real.pi)≤R := by
      have key := (lt_div_iff₀ lp).mp fast
      have enough : 2*(z.im- -Real.pi)≤Real.exp (L/2) := by nlinarith only [θu,key,large]
      have eq : Real.exp mid*Real.exp (L/2)=R := by rw [←Real.exp_add];dsimp only [R,mid];congr 1;ring
      nlinarith only [eq,mul_le_mul_of_nonneg_left enough (Real.exp_pos mid).le]
    have f1 := d1.trans (ENNReal.ofReal_le_ofReal r1)
    have f2 := d2.trans (ENNReal.ofReal_le_ofReal r2)
    have f3 := d3.trans (ENNReal.ofReal_le_ofReal r3)
    have tot := (riemannianEDistOf_triangle s.physicalInducedMetric (φ ⟨x₀,-Real.pi⟩) (φ ⟨mid,-Real.pi⟩) (φ z)).trans (add_le_add f1 ((riemannianEDistOf_triangle s.physicalInducedMetric (φ ⟨mid,-Real.pi⟩) (φ ⟨mid,z.im⟩) (φ z)).trans (add_le_add f2 f3)))
    have pos : 0≤2*Real.exp 1*R := by positivity
    rw [←ENNReal.ofReal_add rp.le pos,←ENNReal.ofReal_add pos (by positivity)] at tot
    exact tot.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by nlinarith only [rp]))
  have subgraph (z:ℂ)(hz:z∈S) : E ((1:ℝ) • s.position (φ z)-(1:ℝ) • s.position y)=logarithmicGraph u z := by simpa using graph z (inside hz)
  have rad : ∀z∈S,R/2≤Real.exp z.re := by intro z hz;have l:=Real.exp_le_exp.mpr hz.1.le;rwa [Real.exp_sub,Real.exp_log (by norm_num : 0 < (2:ℝ))] at l
  have area := an_injected_smooth_logarithmic_patch_on_any_open_domain_of_an_original_surface_has_true_rescaled_area_at_least_its_lebesgue_area_times_the_squared_inner_radius (by norm_num : 0 < (1:ℝ)) op inj (fun z hz=>gm.smooth z (inside hz)) orth subgraph (half_pos rp) rad
  have vol : volume S=ENNReal.ofReal (Real.log 2)*ENNReal.ofReal (c*L) := by rw [show volume S=_ from log_rectangle_volume _ _ _ _];ring_nf
  rw [vol,←mul_assoc,←ENNReal.ofReal_mul (sq_nonneg _),←ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) ln2.le)] at area
  have alg : (R/2)^2*Real.log 2*(c*L)=K*R^2*L := by dsimp only [c];field_simp [ln2.ne'];ring
  rw [alg] at area
  have incl : φ '' S ⊆ {q | riemannianEDistOf s.physicalInducedMetric (φ ⟨x₀,-Real.pi⟩) q<ENNReal.ofReal ((4*Real.exp 1+2)*R)} := by rintro _ ⟨z,hz,rfl⟩;exact dists z hz
  simpa only [ENNReal.ofReal_one,one_pow,one_mul] using area.trans (mul_le_mul_of_nonneg_left (measure_mono incl) bot_le)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.arbitrarily_wide_ordered_logarithmic_trapezoids_force_arbitrarily_large_area_in_a_linear_intrinsic_ball_about_the_inner_material_anchor
