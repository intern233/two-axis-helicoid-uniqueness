import TwoAxisHelicoid.PaperAnyContinuousIntrinsicRadiusControlledByConformalRayLengthsHasFiniteTotalShellResistanceOnAFiniteWindow
import TwoAxisHelicoid.PaperTheActualIntrinsicDistanceFromOneMaterialPointIsControlledByPhysicalConformalSpeedOnEveryHorizontalParameterSegment
import TwoAxisHelicoid.PaperEveryOriginalIdealArcHasFiniteTotalInverseAreaDensityOnDisjointDistantShells
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Function Metric MeasureTheory Manifold
open scoped Topology Manifold ContDiff ENNReal ComplexOrder RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- Divergence of the resistance of the actual intrinsic annuli about one point
gives a one-point filling for the prescribed complex structure on the physical
image, including for annuli that meet the cut locus. -/
theorem paper_construction_2_9_part_2_of_divergent_intrinsic_shell_resistances
    (s : PaperSurface) (o : s.carrier) {M : Set E3} (hs : s.image = M)
    {N : E3 → E3} (normal : IsGeometricUnitNormalField M N)
    {S : ChartedSpace ℂ M} (hS : IsComplexStructureOf M N S)
    (shell : ∀ H > 0, ∃ r R : ℕ → ℝ, (∀ i, H ≤ r i ∧ r i < R i) ∧
      (Pairwise fun i j => Disjoint (Icc (r i) (R i)) (Icc (r j) (R j))) ∧
      (∑' i, (ENNReal.ofReal (R i - r i))^2 / s.physicalRiemannianArea
        {q | (riemannianEDistOf s.physicalInducedMetric o q).toReal ∈ Icc (r i) (R i)}) = ⊤) :
    letI := S
    ∃ T : ChartedSpace ℂ (OnePoint M), letI := T
      IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some : M → OnePoint M) := by
  let _ := S
  let _ := hS.1
  let g := s.physicalInducedMetric
  let _ := punctured_torus_is_path_connected s.modelTorus
  let _ : PathConnectedSpace s.carrier := s.topologicalType.symm.pathConnectedSpace
  let _ := intrinsicSurfaceMetric g
  let ρ (q:s.carrier) := (riemannianEDistOf g o q).toReal
  have val (q:s.carrier) : ρ q = dist o q := by
    dsimp [ρ]
    rw [←intrinsicSurfaceMetric_edist,edist_dist,ENNReal.toReal_ofReal dist_nonneg]
  have cr : Continuous ρ := by
    simpa only [funext val] using (continuous_const.dist continuous_id : Continuous fun q:s.carrier => dist o q)
  by_contra no
  obtain ⟨d,r,R,rp,rr,atlas,_,target,_,cofinal⟩ := raw_nonfillable_surface_has_finite_modulus_collar ⟨s,hs⟩ hS no
  have emb : IsEmbedding (coordinateToEuclidean ∘ s.position) :=
    surfaceCartesianEquiv.symm.toHomeomorph.isEmbedding.comp s.closedEmbedding.isEmbedding
  let j : s.carrier ≃ₜ M := emb.toHomeomorph.trans (Homeomorph.setCongr hs)
  have jp(q:s.carrier) : (j q:E3) = coordinateToEuclidean (s.position q) := rfl
  let u := (r:ℂ)
  have hu : ‖u‖=r := by simp [u,Real.norm_eq_abs,abs_of_pos rp]
  obtain ⟨e,A,ap,ae,inv,window⟩ := genuine_logarithmic_collar_window rp rr atlas target hu (univ_mem : (univ:Set ℂ)∈𝓝 u)
  obtain ⟨Φ,pr,dom,sm,_,conf,_⟩ := raw_dirichlet_parameter s hs j jp normal hS e ae
  let U := ((Ioo 0 A) ×ℂ (Icc (-A/2) (A/2)))
  have sub : U ⊆ e.target := by
    intro z hz
    exact (window z hz.1 (abs_le.mpr ⟨by linarith [hz.2.1],by linarith [hz.2.2]⟩)).1
  let X : ℂ → E3 := fun z => (e.symm z).val
  let D : ℂ → E3 := fun z => fderiv ℝ X z 1
  let F := ρ ∘ Φ
  have phys : (coordinateToEuclidean ∘ s.position) ∘ Φ = X := by
    funext z
    change coordinateToEuclidean (s.position (Φ z)) = (e.symm z).val
    rw [←jp,pr]
    exact congrArg Subtype.val (j.apply_symm_apply _)
  have cf : ContinuousOn F e.target := cr.comp_continuousOn (Φ.contMDiffOn_toFun.continuousOn.mono (fun _ hz=>dom.symm ▸ hz))
  have cd : ContinuousOn D U := (sm.continuousOn_fderiv_of_isOpen e.open_target (by simp)).clm_apply continuousOn_const |>.mono sub
  have md : Measurable D := measurable_fderiv_apply_const ℝ X (1:ℂ)
  have path (y:ℝ) (hy:y∈Icc (-A/2) (A/2)) (v:ℝ) (hv:v∈Ioo (0:ℝ) A)
      (w:ℝ) (hw:w∈Ioo (0:ℝ) A) (vw:v≤w) :
      F ⟨v,y⟩ - F ⟨w,y⟩ ≤ ∫ t in v..w,‖D ⟨t,y⟩‖ := by
    have into : MapsTo (fun t:ℝ => (⟨t,y⟩:ℂ)) (Icc v w) U :=
      fun _ ht => ⟨⟨hv.1.trans_le ht.1,ht.2.trans_lt hw.2⟩,hy⟩
    have line : Continuous (fun t:ℝ => (⟨t,y⟩:ℂ)) := by
      have eq : (fun t:ℝ => (⟨t,y⟩:ℂ)) = fun t:ℝ => (t:ℂ)+(y:ℂ)*I := by
        funext t
        exact (Complex.re_add_im ⟨t,y⟩).symm
      rw [eq]
      fun_prop
    exact actual_physical_conformal_speed_on_a_parameter_segment_controls_the_change_of_original_intrinsic_radius
      s o Φ phys vw (fun t ht => dom.symm ▸ sub (into ht)) (cd.norm.comp line.continuousOn into)
  have escape (B:ℝ) : ∃δ>0,∀ z:ℂ,0<z.re→z.re<δ→z.im∈Icc (-A/2) (A/2)→B<F z := by
    let b := max B 0
    have bp : 0 ≤ b := le_max_right _ _
    let T := {q:s.carrier | riemannianEDistOf g o q ≤ ENNReal.ofReal b}
    have compact : IsCompact T := all_closed_intrinsic_balls_for_the_original_physical_metric_are_compact s o bp
    obtain ⟨h,rh,far⟩ := cofinal (j '' T) (compact.image j.continuous)
    have lim : Continuous (fun x:ℝ => r*Real.exp x) := continuous_const.mul Real.continuous_exp
    obtain ⟨δ,δp,small⟩ := Metric.mem_nhds_iff.mp
      (lim.continuousAt.preimage_mem_nhds (Iio_mem_nhds (show r*Real.exp 0<h by simpa using rh)))
    refine ⟨δ,δp,?_⟩
    intro z xp xt _hy
    have law : ‖u*Complex.exp z‖=r*Real.exp z.re := by rw [norm_mul,hu,Complex.norm_exp]
    have low : r<‖u*Complex.exp z‖ := by rw [law];simpa using mul_lt_mul_of_pos_left (Real.one_lt_exp_iff.mpr xp) rp
    have high : ‖u*Complex.exp z‖<h := by rw [law];apply small;rw [mem_ball_zero_iff,Real.norm_eq_abs,abs_of_pos xp];exact xt
    by_contra! near
    apply far _ low high
    refine ⟨Φ z,?_,?_⟩
    · change riemannianEDistOf g o (Φ z) ≤ ENNReal.ofReal b
      rw [←intrinsicSurfaceMetric_edist,edist_dist]
      apply ENNReal.ofReal_le_ofReal
      rw [←val]
      exact near.trans (le_max_left B 0)
    · rw [pr,comp_apply,j.apply_symm_apply,inv]
  let mass (lo hi:ℝ) := s.physicalRiemannianArea {q | ρ q ∈ Icc lo hi}
  obtain ⟨H,hp,summ⟩ := finite_conformal_window_bounds_inverse_shell_resistances_for_every_radius_controlled_by_actual_horizontal_path_lengths
    F D ap (show -A/2<A/2 by linarith) (cf.mono sub) cd md path escape mass (by
      intro lo hi
      let T := {z∈U | F z∈Icc lo hi}
      have mu : MeasurableSet U := Complex.measurableEquivRealProd.measurable (measurableSet_Ioo.prod measurableSet_Icc)
      have mt : MeasurableSet T := by
        let T' : Set e.target := {w | w.val∈U ∧ F w.val∈Icc lo hi}
        have m : MeasurableSet T' := (mu.preimage continuous_subtype_val.measurable).inter
          (measurableSet_Icc.preimage (continuousOn_iff_continuous_domRestrict.mp cf).measurable)
        have eq : T=Subtype.val '' T' := by
          ext z
          constructor
          · intro hz
            exact ⟨⟨z,sub hz.1⟩,hz,rfl⟩
          · rintro ⟨w,hw,rfl⟩
            exact hw
        rw [eq]
        exact e.open_target.isOpenEmbedding_subtypeVal.measurableEmbedding.measurableSet_image.mpr m
      have id := actual_conformal_parameter_area_identity s Φ mt (fun z hz=>dom.symm ▸ sub hz.1) X phys
        (fun z hz => conf z (sub hz.1))
      change (∫⁻z in T,ENNReal.ofReal (‖fderiv ℝ X z 1‖^2)) ≤ _
      rw [←id]
      exact measure_mono (by rintro _ ⟨z,hz,rfl⟩; exact hz.2))
  obtain ⟨lo,hi,hw,hd,div⟩ := shell H hp
  exact (summ lo hi hw hd).ne div
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_construction_2_9_part_2_of_divergent_intrinsic_shell_resistances
