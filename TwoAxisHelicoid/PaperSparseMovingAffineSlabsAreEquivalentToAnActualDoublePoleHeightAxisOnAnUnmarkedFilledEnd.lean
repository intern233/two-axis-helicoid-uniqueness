import TwoAxisHelicoid.PaperSparsePhysicalSlabsSelectAProperRotationWithAnActualRotatedHeightDoublePole
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Complex Function Filter Metric Topology Matrix
open scoped Topology Matrix Manifold ContDiff RealInnerProductSpace

/-- In any genuine measured chart the existence of arbitrarily sparse,
freely translated affine slabs of reciprocal width, with independent unit
normals on each circle, is equivalent to the existence of a double-pole
physical height axis. -/
theorem sparse_moving_affine_slabs_iff_a_true_physical_double_pole_axis
    {M : Set E3} (raw : IsEmbeddedMinimalPuncturedTorus M) {N : E3 → E3}
    (normal : IsGeometricUnitNormalField M N) {S : ChartedSpace ℂ M} (hS : IsComplexStructureOf M N S) :
    letI := S
    ∀ (E : PuncturedComplexEnd M), E.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M →
    ((∃ C>0, ∀ ε>0, ∃ r∈Ioo (0:ℝ) ε, ∃ a:E3, ‖a‖=1 ∧ ∃ c:ℝ, ∀ z:ℂ, ‖z‖=r →
      |inner ℝ a (E.coord.symm z:E3)-c|≤C/r) ↔
    ∃ a:E3, ‖a‖=1 ∧ MeromorphicAt (paperChartDirectionalHeight N E.coord a) 0 ∧
      meromorphicOrderAt (paperChartDirectionalHeight N E.coord a) 0=((-2:ℤ):WithTop ℤ)) := by
  let _ := S
  let _ := hS.1
  intro E he
  constructor
  · rintro ⟨C,cp,slabs⟩
    obtain ⟨a,unit,_,charts⟩ := sparse_physical_slabs_with_variable_normals_select_a_unique_height_axis_of_exact_order_minus_two raw normal hS E he C cp slabs
    exact ⟨a,unit,(charts E he).1,(charts E he).2.1⟩
  rintro ⟨a,unit,mer,order⟩
  obtain ⟨target,_,_,_,P,measure⟩ := raw_annular_horizontal_chart_data raw normal hS E he
  let h := paperChartDirectionalHeight N E.coord a
  let H := fun z => (fun j => (a j:ℂ)) ⬝ᵥ (fun j => P j z)
  let Y := (fun q:M => WithLp.ofLp (q:E3)) ∘ E.coord.symm
  have data : ∀ᶠ z in 𝓝[≠] (0:ℂ), (H z).re=WithLp.ofLp a ⬝ᵥ Y z ∧ HasDerivAt H (h z) z := by
    filter_upwards [target,measure 0,measure 1,measure 2] with z hz h0 h1 h2
    constructor
    · simp only [H,vec3_dotProduct,add_re,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,h0.1,h1.1,h2.1]
      rfl
    · have eq := paper_chart_directional_height_actual raw hS normal.continuous normal.unit E.coord he z hz a
      rw [show h z=paperChartDirectionalHeight N E.coord a z from rfl,eq,Fin.sum_univ_three]
      simpa only [H,vec3_dotProduct] using!
        (((h0.2.const_mul (a 0:ℂ)).add (h1.2.const_mul (a 1:ℂ))).add (h2.2.const_mul (a 2:ℂ)))
  have md : deriv H=ᶠ[𝓝[≠] (0:ℂ)] h := data.mono fun _ h=>h.2.deriv
  have prim := meromorphic_primitive_order_of_negative_derivative (data.mono fun _ e=>e.2.differentiableAt) (mer.congr md.symm)
    ((meromorphicOrderAt_congr md).trans order) (show (-2:ℤ)<0 by norm_num)
  have simple : meromorphicOrderAt H 0=((-1:ℤ):WithTop ℤ) := by simpa only [show (-2:ℤ)+1= -1 by norm_num] using prim.2.2
  obtain ⟨u,au,_,fac⟩ := (meromorphicOrderAt_eq_int_iff prim.1).mp simple
  let C := ‖u 0‖+1
  have cp : 0<C := by dsimp [C]; positivity
  have bound : ∀ᶠ z in 𝓝[≠] (0:ℂ), ‖u z‖<C :=
    (au.continuousAt.tendsto.norm.eventually_lt_const (show ‖u 0‖<C by dsimp [C]; linarith)).filter_mono nhdsWithin_le_nhds
  obtain ⟨d,dp,lim⟩ := Metric.mem_nhdsWithin_iff.mp ((data.and fac).and bound)
  refine ⟨C,cp,?_⟩
  intro ε ep
  obtain ⟨r,rp,rt⟩ := exists_between (lt_min ep dp)
  refine ⟨r,⟨rp,rt.trans_le (min_le_left _ _)⟩,a,unit,0,?_⟩
  intro z size
  have small : z∈ball 0 d ∩ {0}ᶜ :=
    ⟨mem_ball_zero_iff.mpr (size ▸ rt.trans_le (min_le_right _ _)),norm_pos_iff.mp (size ▸ rp)⟩
  obtain ⟨⟨⟨meas,_⟩,formula⟩,ub⟩ := lim small
  have physical : (H z).re=inner ℝ a (E.coord.symm z:E3) := by
    rw [meas]
    exact (disk_cartesian_inner _ _).symm
  rw [sub_zero,←physical]
  refine (abs_re_le_norm _).trans ?_
  rw [formula,sub_zero,_root_.zpow_neg_one,smul_eq_mul,norm_mul,norm_inv,size]
  simpa only [div_eq_inv_mul] using (mul_le_mul_of_nonneg_left ub.le (inv_nonneg.mpr rp.le))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.sparse_moving_affine_slabs_iff_a_true_physical_double_pole_axis
