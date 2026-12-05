import TwoAxisHelicoid.PaperEveryTrueNormalizedIntrinsicBallAroundARemoteMaterialMarkCarriesDivergentActualCurvatureMassIfMuchHigherCurvatureIsReachedAtVanishingNormalizedOriginalPathLength
import TwoAxisHelicoid.PaperMuchHigherCurvatureAtVanishingNormalizedOriginalPathLengthForcesEveryTrueIntrinsicBallAboutThatRemoteMarkToHaveDivergentNormalizedArea
import TwoAxisHelicoid.PaperACommonShrinkingRadiusInsideTheExpandingOneSidedVariationalDiskRetainsDivergentCurvatureMassAndDivergentAreaEvenInTheLargerCenterCurvatureUnits
set_option maxHeartbeats 1000000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace Manifold Bundle MeasureTheory
open scoped Topology RealInnerProductSpace ContDiff Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Integral.Measure
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- An expanding actual normal disk lies on one side of a ceiling at
vanishing normalized distance from its center. A shrinking concentric
disk has unbounded area even in those same center curvature units. -/
theorem every_first_merger_forces_a_true_expanding_normal_disk_in_its_fixed_center_curvature_units_with_a_vanishing_ceiling_and_a_shrinking_concentric_disk_carrying_unbounded_area_and_curvature_mass
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {m:E3}(flat:IsFlatBlowdownPlane D.atlas m 0){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν):
    let X:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
    let κ:=fun i=>surfaceCurvatureScale (fun u=>a i • s.position u)
    ∃n:E3,(n=m ∨ n= -m) ∧ IsFlatBlowdownPlane D.atlas n 0 ∧ ∃w∈D.P,inner ℝ w n=0 ∧ ‖w‖=1 ∧
    ∃(p q:ℕ→s.carrier)(e R:ℕ→ℝ),Tendsto e (D.l:Filter ℕ) (𝓝 0) ∧ Tendsto R (D.l:Filter ℕ) atTop ∧
    let c:=fun i=>κ i (p i)
    let o:=fun i=>X i (p i)
    let Z:=fun i (u:s.carrier)=>c i • (X i u-o i)
    let h:=fun i (u:s.carrier)=>inner ℝ (X i u-o i) n
    let S:=ActualSecondaryCurvatureConcentrations s a (fun i=>(c i)⁻¹) o (D.l:Filter ℕ)
    Tendsto o (D.l:Filter ℕ) (𝓝 w) ∧ Tendsto c (D.l:Filter ℕ) atTop ∧ (0:E3)∈S ∧
    (∀ᶠ i in (D.l:Filter ℕ),∀u:s.carrier,HasShortPhysicalPath (X i) (p i) u (R i)→inner ℝ (X i u) n≤(R i)⁻¹) ∧
    (∀ᶠ i in (D.l:Filter ℕ),∀u:s.carrier,HasShortPhysicalPath (X i) (p i) u (R i/c i)→h i u*κ i u≤e i) ∧
    (∀ᶠ i in (D.l:Filter ℕ),¬HasShortPhysicalPath (X i) (p i) (q i) (R i/c i)) ∧
    (∀M>0,∀ᶠ i in (D.l:Filter ℕ),¬HasShortPhysicalPath (X i) (p i) (q i) (M/c i)) ∧
    (∃y:E3,0< inner ℝ y n ∧ Tendsto (fun i=>Z i (q i)) (D.l:Filter ℕ) (𝓝 y) ∧
      (∃δ>0,∀ᶠ i in (D.l:Filter ℕ),δ≤(c i)⁻¹*κ i (q i)) ∧
      (y∈S ∨ ∃ζ>0,∀z∈S,ζ≤|inner ℝ z n-inner ℝ y n|)) ∧
    ∃(G d:ℕ→ℝ),Tendsto G (D.l:Filter ℕ) atTop ∧ (∀i,0<d i) ∧ Tendsto d (D.l:Filter ℕ) (𝓝 0) ∧
      (∀ᶠ i in (D.l:Filter ℕ),(G i)⁻¹≤(d i)^2 ∧ IsNormalIntrinsicBall s.physicalInducedMetric (p i) ((G i/c i)/a i) ∧
      ∀u:s.carrier,riemannianEDistOf s.physicalInducedMetric (p i) u<ENNReal.ofReal ((G i/c i)/a i)→inner ℝ (Z i u) n<(G i)⁻¹) ∧
      let V:=fun i=>{u|riemannianEDistOf s.physicalInducedMetric (p i) u<ENNReal.ofReal ((d i/c i)/a i)}
      Tendsto (fun i=>∫u in V i,-2*surfaceGaussianCurvature s.physicalInducedMetric u ∂s.physicalRiemannianArea) (D.l:Filter ℕ) atTop ∧
      Tendsto (fun i=>s.physicalRiemannianArea.real (V i)/((1/c i)/a i)^2) (D.l:Filter ℕ) atTop := by
  intro X κ
  obtain ⟨n,sg,cn,w,ws,wh,wu,p,q,e,R,ez,rg,pw,pc,hit,roof,law,outside,escape,above,⟨G,_,gg,_,disk⟩,r,δ,dz,_,hot,path,_⟩:=every_genuine_first_merger_has_an_exact_unit_curvature_mark_on_an_expanding_normal_exponential_disk_with_vanishing_normalized_ceiling_and_intrinsically_concentric_strong_macroscopic_spirals D flat normal
  let c:=fun i=>κ i (p i)
  let τ:=fun i=>(1/c i)/a i
  let V:=fun i (ρ:ℝ)=>{u|riemannianEDistOf s.physicalInducedMetric (p i) u<ENNReal.ofReal ((ρ/c i)/a i)}
  let mass:=fun i ρ=>∫u in V i ρ,-2*surfaceGaussianCurvature s.physicalInducedMetric u ∂s.physicalRiemannianArea
  let area:=fun i ρ=>s.physicalRiemannianArea.real (V i ρ)
  have nz:w≠0:=norm_ne_zero_iff.mp (by rw [wu];norm_num)
  have allMass:=higher_curvature_at_vanishing_normalized_true_path_length_forces_divergent_actual_gaussian_curvature_mass_in_every_fixed_normalized_intrinsic_ball_about_the_same_remote_material_mark s p r nz D.marks.positive (D.marks.shrinks.mono_left D.finer) pc dz pw hot path
  have allArea:=much_higher_curvature_at_vanishing_normalized_true_path_length_forces_every_fixed_intrinsic_ball_about_the_same_remote_mark_to_have_divergent_actual_area_in_that_normalization s p r nz D.marks.positive (D.marks.shrinks.mono_left D.finer) pc dz pw hot path
  have positive:∀ᶠ i in (D.l:Filter ℕ),0<τ i:=(pc.eventually_gt_atTop 0).mono (fun i hi=>div_pos (div_pos zero_lt_one hi) (D.marks.positive i))
  have normArea(ρ:ℝ)(rp:0<ρ):Tendsto (fun i=>area i ρ/(ρ*τ i)^2) (D.l:Filter ℕ) atTop:=by
    apply (allArea ρ rp).congr
    intro i
    change area i ρ/((ρ/c i)/a i)^2=area i ρ/(ρ*τ i)^2
    dsimp only [τ];ring
  obtain ⟨d,dp,small,ceiling,massGrow,areaGrow⟩:=a_single_shrinking_normalized_radius_preserves_divergence_of_true_curvature_mass_and_area_even_when_area_is_measured_in_the_larger_center_curvature_units D.finer gg positive mass area allMass normArea
  refine ⟨n,sg,cn,w,ws,wh,wu,p,q,e,R,ez,rg,pw,pc,hit,roof,law,outside,escape,above,G,d,gg,dp,small,?_,massGrow,areaGrow⟩
  filter_upwards [disk,ceiling] with i info room
  exact ⟨room,info.1,info.2.2⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_first_merger_forces_a_true_expanding_normal_disk_in_its_fixed_center_curvature_units_with_a_vanishing_ceiling_and_a_shrinking_concentric_disk_carrying_unbounded_area_and_curvature_mass
