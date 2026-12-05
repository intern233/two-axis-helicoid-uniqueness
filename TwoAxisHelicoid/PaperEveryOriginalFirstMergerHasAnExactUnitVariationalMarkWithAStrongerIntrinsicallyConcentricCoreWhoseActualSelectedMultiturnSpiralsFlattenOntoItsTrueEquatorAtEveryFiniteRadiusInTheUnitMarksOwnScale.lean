import TwoAxisHelicoid.PaperEveryCentrallyAccessibleHigherCurvatureSpiralFlattensOnEachFiniteRadiusOfAMovingOriginalMagnificationHavingAVanishingOneSidedCeilingOnAllFiniteIntrinsicWindows
import TwoAxisHelicoid.PaperEveryGenuineFirstMergerHasAnExactUnitCurvatureMarkOnAnExpandingTrueNormalExponentialDiskEntirelyBelowAVanishingNormalizedCeilingWithEscapingPositiveCurvatureAndIntrinsicallyConcentricStrongMacroscopicSpirals
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex Matrix InnerProductSpace Manifold Bundle
open scoped Topology ContDiff Manifold RealInnerProductSpace ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace
theorem the_intrinsically_concentric_stronger_core_of_an_exact_unit_variational_mark_in_every_first_merger_has_its_own_selected_original_multiturn_spirals_flatten_onto_the_unit_marks_true_equator_at_every_finite_radius_with_bounded_material_travel_from_that_same_unit_mark :
    ∃W>0,∀{s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {m:E3},IsFlatBlowdownPlane D.atlas m 0→∀{ν:E3→E3},IsGeometricUnitNormalField s.image ν→
    let X:=fun i (u:s.carrier)=>a i • coordinateToEuclidean (s.position u)
    let κ:=fun i=>surfaceCurvatureScale (fun u=>a i • s.position u)
    ∃n:E3,(n=m ∨ n= -m) ∧ IsFlatBlowdownPlane D.atlas n 0 ∧ ∃w∈D.P,inner ℝ w n=0 ∧ ‖w‖=1 ∧
    ∃(p r:ℕ→s.carrier)(G d:ℕ→ℝ),
    let c:=fun i=>κ i (p i)
    let Z:=fun i (u:s.carrier)=>c i • (X i u-X i (p i))
    Tendsto (fun i=>X i (p i)) (D.l:Filter ℕ) (𝓝 w) ∧ Tendsto c (D.l:Filter ℕ) atTop ∧
    (0:E3)∈ActualSecondaryCurvatureConcentrations s a (fun i=>(c i)⁻¹) (fun i=>X i (p i)) (D.l:Filter ℕ) ∧
    Tendsto G (D.l:Filter ℕ) atTop ∧ Tendsto d (D.l:Filter ℕ) (𝓝 0) ∧
    Tendsto (fun i=>Z i (r i)) (D.l:Filter ℕ) (𝓝 0) ∧ Tendsto (fun i=>(c i)⁻¹*κ i (r i)) (D.l:Filter ℕ) atTop ∧
    (∀ᶠ i in (D.l:Filter ℕ),HasShortPhysicalPath (X i) (p i) (r i) (d i/c i)) ∧
    (∀ᶠ i in (D.l:Filter ℕ),IsNormalIntrinsicBall s.physicalInducedMetric (p i) ((G i/c i)/a i) ∧
      (∀u:s.carrier,HasShortPhysicalPath (X i) (p i) u (G i/c i)→inner ℝ (Z i u) n<(G i)⁻¹) ∧
      ∀u:s.carrier,riemannianEDistOf s.physicalInducedMetric (p i) u<ENNReal.ofReal ((G i/c i)/a i)→inner ℝ (Z i u) n<(G i)⁻¹) ∧
    ∀{M:ℕ},24≤M→∀slope>0,∃σ L C:ℝ,0<σ ∧ σ ≤ slope ∧ 0<L ∧ 1≤C ∧
    (∀ᶠ i in (D.l:Filter ℕ),Nonempty (OppositelyOrientedOriginalInterleavingSheets s ν (a i) (r i) (C/κ i (r i)) L M σ)) ∧
    ∀R>0,∃K>0,∀η>0,∀ᶠ i in (D.l:Filter ℕ),∀Q:OppositelyOrientedOriginalInterleavingSheets s ν (a i) (r i) (C/κ i (r i)) L M σ,
      let H:=Q.first
      let J:=Ioo (H.α+W) (H.α+2*Real.pi*(M:ℝ)-W)
      let mark:=fun θ:ℝ=>H.Ψ (⟨Real.log (R/c i),θ⟩:ℂ)
      (∀θ∈J,|inner ℝ (Z i (mark θ)) n|<η ∧ HasShortPhysicalPath (X i) (p i) (mark θ) (K/c i)) ∧
      ∀θ∈J,θ+2*Real.pi∈J→∀v:s.carrier,Z i v∈segment ℝ (Z i (mark θ)) (Z i (mark (θ+2*Real.pi)))→|inner ℝ (Z i v) n|<η:=by
  obtain ⟨W,wp,flatten⟩:=a_higher_curvature_original_spiral_anchored_within_vanishing_scaled_material_distance_of_a_moving_mark_flattens_on_every_finite_magnified_radius_if_all_finite_true_path_windows_have_a_vanishing_one_sided_ceiling
  refine ⟨W,wp,?_⟩
  intro s core a D m flat ν normal X κ
  obtain ⟨n,sg,fn,w,ws,wh,wu,p,_,_,_,_,_,ow,cg,hit,_,_,_,_,_,⟨G,_,gg,_,window⟩,r,d,dz,rz,high,path,_,spirals⟩:=every_genuine_first_merger_has_an_exact_unit_curvature_mark_on_an_expanding_normal_exponential_disk_with_vanishing_normalized_ceiling_and_intrinsically_concentric_strong_macroscopic_spirals D flat normal
  let c:=fun i=>κ i (p i)
  let Z:=fun i (u:s.carrier)=>c i • (X i u-X i (p i))
  have cap:∀ᶠ i in (D.l:Filter ℕ),∀u:s.carrier,HasShortPhysicalPath (X i) (p i) u (G i/c i)→inner ℝ (Z i u) n<(G i)⁻¹:=window.mono (fun i h=>h.2.1)
  refine ⟨n,sg,fn,w,ws,wh,wu,p,r,G,d,ow,cg,hit,gg,dz,rz,high,path,window,?_⟩
  intro M count slope sp
  let V:=2+2*Real.pi*(M:ℝ)
  have vp:0<V:=by dsimp only [V];positivity
  let τ:=min slope (min (1/4:ℝ) (1/(8*V)))
  have τp:0<τ:=lt_min sp (lt_min (by norm_num) (div_pos zero_lt_one (mul_pos (by norm_num) vp)))
  obtain ⟨σ,L,C,σp,σt,Lp,Cb,graphs⟩:=spirals M count τ τp
  have σ₀:σ≤1/4:=(σt.trans (min_le_right _ _)).trans (min_le_left _ _)
  have σ₁:σ≤1/(8*V):=(σt.trans (min_le_right _ _)).trans (min_le_right _ _)
  have small:σ^2≤1/4:=by nlinarith only [sq_nonneg σ,mul_self_le_mul_self σp.le σ₀]
  have tiny:σ*V≤1/8:=by have h:=(le_div_iff₀ (mul_pos (by norm_num:0<(8:ℝ)) vp)).mp σ₁;linarith only [h]
  have cp:=zero_lt_one.trans_le Cb
  let ℓ:=fun i=>C/κ i (r i)
  have rp:∀ᶠ i in (D.l:Filter ℕ),0<κ i (r i):=by
    filter_upwards [cg.eventually_gt_atTop 0,high.eventually_gt_atTop 0] with i pos v
    exact pos_of_mul_pos_right v (inv_pos.mpr pos).le
  have lp:∀ᶠ i in (D.l:Filter ℕ),0<ℓ i:=rp.mono (fun i hi=>div_pos cp hi)
  have lz:Tendsto (fun i=>c i*ℓ i) (D.l:Filter ℕ) (𝓝 0):=by
    have z:Tendsto (fun i=>C/((c i)⁻¹*κ i (r i))) (D.l:Filter ℕ) (𝓝 0):=tendsto_const_nhds.div_atTop high
    exact z.congr (fun i=>by dsimp only [ℓ];simp [div_eq_mul_inv,mul_comm,mul_left_comm])
  refine ⟨σ,L,C,σp,σt.trans (min_le_left _ _),Lp,Cb,graphs,?_⟩
  intro R Rp
  obtain ⟨K,kp,full⟩:=flatten D.marks.positive cg gg dz lp lz (show 1≤M by omega) Lp σp.le small tiny fn.1 rz path cap R Rp
  refine ⟨K,kp,?_⟩
  intro η ep
  filter_upwards [full η ep] with i flat
  intro Q H J mark
  have low(θ:ℝ)(θj:θ∈J):|inner ℝ (Z i (mark θ)) n|<η ∧ HasShortPhysicalPath (X i) (p i) (mark θ) (K/c i):=flat _ H θ θj
  refine ⟨low,?_⟩
  intro θ θj nextAngle v ⟨a₀,a₁,p₀,p₁,sum,same⟩
  have first:=abs_lt.mp (low θ θj).1
  have last:=abs_lt.mp (low _ nextAngle).1
  have eq:=congrArg (fun y:E3=>inner ℝ y n) same
  change inner ℝ (a₀ • Z i (mark θ)+a₁ • Z i (mark (θ+2*Real.pi))) n=inner ℝ (Z i v) n at eq
  rw [inner_add_left] at eq
  rw [show inner ℝ (a₀ • Z i (mark θ)) n = a₀*inner ℝ (Z i (mark θ)) n from real_inner_smul_left _ _ _,show inner ℝ (a₁ • Z i (mark (θ+2*Real.pi))) n=a₁*inner ℝ (Z i (mark (θ+2*Real.pi))) n from real_inner_smul_left _ _ _] at eq
  change |inner ℝ (Z i v) n|<η
  apply abs_lt.mpr
  rcases p₀.eq_or_lt with zero|pos
  · rw [←zero,zero_add] at sum;rw [←zero,zero_mul,zero_add,sum,one_mul] at eq
    simpa only [←eq] using last
  obtain ⟨A,B⟩:=first
  obtain ⟨E,F⟩:=last
  constructor
  · nlinarith only [eq,mul_lt_mul_of_pos_left A pos,mul_le_mul_of_nonneg_left E.le p₁,show (a₀+a₁)*(-η)= -η by rw [sum,one_mul]]
  · nlinarith only [eq,mul_lt_mul_of_pos_left B pos,mul_le_mul_of_nonneg_left F.le p₁,show (a₀+a₁)*η=η by rw [sum,one_mul]]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_intrinsically_concentric_stronger_core_of_an_exact_unit_variational_mark_in_every_first_merger_has_its_own_selected_original_multiturn_spirals_flatten_onto_the_unit_marks_true_equator_at_every_finite_radius_with_bounded_material_travel_from_that_same_unit_mark
