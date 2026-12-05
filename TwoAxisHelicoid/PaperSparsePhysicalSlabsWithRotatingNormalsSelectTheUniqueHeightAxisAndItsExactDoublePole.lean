import TwoAxisHelicoid.PaperSparseAffineSlabsWithVaryingUnitNormalsSelectAFixedMeromorphicHeightDirection
import TwoAxisHelicoid.PaperAnyNonzeroMeromorphicHeightDirectionForcesEssentialActualGaussInEveryUnmarkedFilledChart
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Metric Topology Function Matrix
open scoped Topology Matrix Manifold ContDiff RealInnerProductSpace

/-- Arbitrarily small material circles in translated slabs of half-width
C/r select a unique height axis. Each slab may use its own normal and offset.
In the selected frame the true height form has its exact double pole in every
genuine end chart, and the unmarked actual Gauss map is essential. -/
theorem sparse_physical_slabs_with_variable_normals_select_a_unique_height_axis_of_exact_order_minus_two
    {M : Set E3} (raw : IsEmbeddedMinimalPuncturedTorus M) {N : E3 → E3}
    (normal : IsGeometricUnitNormalField M N) {S : ChartedSpace ℂ M} (hS : IsComplexStructureOf M N S) :
    letI := S
    ∀ (E : PuncturedComplexEnd M), E.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M →
    ∀ C>0, (∀ ε>0, ∃ r∈Ioo (0:ℝ) ε, ∃ a:E3, ‖a‖=1 ∧ ∃ c:ℝ, ∀ z:ℂ, ‖z‖=r →
      |inner ℝ a (E.coord.symm z:E3)-c|≤C/r) →
    ∃ a : E3, ‖a‖=1 ∧
      (∃ T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ),
        (∀ x y, T x ⬝ᵥ T y=x ⬝ᵥ y) ∧ (∀ x y,T x ⨯₃ T y=T (x ⨯₃ y)) ∧
        ∀ x, T x 2=inner ℝ (coordinateToEuclidean x) a) ∧
      ∀ D : PuncturedComplexEnd M, D.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M →
        MeromorphicAt (paperChartDirectionalHeight N D.coord a) 0 ∧
        meromorphicOrderAt (paperChartDirectionalHeight N D.coord a) 0=((-2:ℤ):WithTop ℤ) ∧
        (∀ b:E3, MeromorphicAt (paperChartDirectionalHeight N D.coord b) 0 → cross3 a b=0) ∧
        ¬ MeromorphicAt (immersionGaussMap ((fun q:M => WithLp.ofLp (q:E3)) ∘ D.coord.symm)) 0 := by
  let _ := S
  let _ := hS.1
  intro E he C cp thin
  obtain ⟨target,_,_,_,P,measure⟩ := raw_annular_horizontal_chart_data raw normal hS E he
  let Y := (fun q:M => WithLp.ofLp (q:E3)) ∘ E.coord.symm
  have all : ∀ᶠ z in 𝓝[≠] (0:ℂ), ∀ j, (P j z).re=Y z j ∧ HasDerivAt (P j) (immersionComplexCoefficient Y z j) z :=
    Filter.eventually_all.mpr measure
  obtain ⟨R,rp,localP⟩ := Metric.mem_nhdsWithin_iff.mp all
  let U := {z:ℂ | 0<‖z‖ ∧ ‖z‖<R}
  have op : IsOpen U := (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have data (z : ℂ) (hz : z∈U) := localP (show z∈ball 0 R ∩ {0}ᶜ from ⟨mem_ball_zero_iff.mpr hz.2,norm_pos_iff.mp hz.1⟩)
  have an (j : Fin 3) (z : ℂ) (zp : 0<‖z‖) (zt : ‖z‖<R) : AnalyticAt ℂ (P j) z :=
    DifferentiableOn.analyticAt (fun w hw=>(data w hw j).2.differentiableAt.differentiableWithinAt) (op.mem_nhds ⟨zp,zt⟩)
  obtain ⟨a,unit,B,_,cap⟩ := moving_sparse_affine_slabs_select_one_fixed_inverse_square_direction P rp cp an (by
    intro ε ep
    obtain ⟨r,rr,v,hv,c,sl⟩ := thin (min ε R) (lt_min ep rp)
    refine ⟨r,⟨rr.1,rr.2.trans_le (min_le_left _ _)⟩,v,hv,c,?_⟩
    intro z h
    have hz : z∈U := ⟨h ▸ rr.1,h ▸ rr.2.trans_le (min_le_right _ _)⟩
    have measured : ((fun j => (v j:ℂ)) ⬝ᵥ (fun j => P j z)).re=WithLp.ofLp v ⬝ᵥ Y z := by
      simp only [vec3_dotProduct,add_re,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,(data z hz 0).1,(data z hz 1).1,(data z hz 2).1]
    rw [measured,←disk_cartesian_inner]
    exact sl z h)
  let H := paperChartDirectionalHeight N E.coord a
  let f := fun z => (fun j => (a j:ℂ)) ⬝ᵥ (fun j => deriv (P j) z)
  have af (z : ℂ) (p : 0<‖z‖) (s : ‖z‖<R) : AnalyticAt ℂ f z := by
    simpa only [f,vec3_dotProduct] using! (((analyticAt_const.mul (an 0 z p s).deriv).add
      (analyticAt_const.mul (an 1 z p s).deriv)).add (analyticAt_const.mul (an 2 z p s).deriv) :
      AnalyticAt ℂ (fun w => (a 0:ℂ)*deriv (P 0) w+(a 1:ℂ)*deriv (P 1) w+(a 2:ℂ)*deriv (P 2) w) z)
  have eq : H =ᶠ[𝓝[≠] (0:ℂ)] f := by
    filter_upwards [target,all] with z hz meas
    change paperChartDirectionalHeight N E.coord a z=_
    rw [paper_chart_directional_height_actual raw hS normal.continuous normal.unit E.coord he z hz a,Fin.sum_univ_three]
    simp only [f,vec3_dotProduct,(meas 0).2.deriv,(meas 1).2.deriv,(meas 2).2.deriv]
    rfl
  have mer : MeromorphicAt f 0 := by
    apply meromorphic_of_sparse_circle_norm_bounds rp (fun z p s=>(af z p s).differentiableAt) 2 B
    obtain ⟨t,tp,lim⟩ := Metric.mem_nhdsWithin_iff.mp cap
    intro ε ep
    obtain ⟨r,r0,rt⟩ := exists_between (lt_min tp ep)
    refine ⟨r,r0,rt.trans_le (min_le_right _ _),?_⟩
    intro z size
    rw [←size]
    exact lim (show z∈ball 0 t ∩ {0}ᶜ from ⟨mem_ball_zero_iff.mpr (size ▸ rt.trans_le (min_le_left _ _)),norm_pos_iff.mp (size ▸ r0)⟩)
  have mh := mer.congr eq.symm
  have nz : a≠0 := norm_pos_iff.mp (unit.symm ▸ zero_lt_one)
  obtain ⟨d,low,cross⟩ := every_possible_meromorphic_height_axis_has_a_true_pole_and_is_unique_across_all_actual_end_charts raw normal hS E he a nz mh
  have ord : meromorphicOrderAt f 0=(d:WithTop ℤ) := (meromorphicOrderAt_congr eq).symm.trans (cross E he).2.1
  have exactOrder : d= -2 := by
    by_contra wrong
    have negative : 2+d<0 := by omega
    let J := fun z : ℂ => z^2*f z
    have jOrder : meromorphicOrderAt J 0=((2+d:ℤ):WithTop ℤ) := by
      have mi := (analyticAt_id (𝕜:=ℂ) (z:=(0:ℂ))).meromorphicAt
      change meromorphicOrderAt ((id:ℂ→ℂ)^2*f) 0=_
      rw [meromorphicOrderAt_mul (mi.pow 2) mer,meromorphicOrderAt_pow mi,meromorphicOrderAt_id,ord]
      norm_num
    have jneg : meromorphicOrderAt J 0<0 := by rw [jOrder];exact_mod_cast negative
    have escapes := (tendsto_norm_cobounded_atTop.comp (tendsto_cobounded_of_meromorphicOrderAt_neg (f:=J) jneg)).eventually_gt_atTop B
    obtain ⟨z,small,big⟩ := (cap.and escapes).exists
    change B<‖z^2*f z‖ at big
    rw [norm_mul,norm_pow] at big
    exact big.not_ge small
  refine ⟨a,unit,disk_frame_with_prescribed_halfspace a unit,?_⟩
  intro D hd
  obtain ⟨mD,oD,uD⟩ := cross D hd
  exact ⟨mD,oD.trans (by rw [exactOrder]),uD,a_nonzero_meromorphic_height_direction_forces_the_actual_gauss_quotient_to_be_essential_in_every_chart raw normal hS E he a nz mh D hd⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.sparse_physical_slabs_with_variable_normals_select_a_unique_height_axis_of_exact_order_minus_two
