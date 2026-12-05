import TwoAxisHelicoid.PaperTranslatedLogRadiusIsSubharmonicInTheTrueAxialDisk
import TwoAxisHelicoid.PaperPhysicalDiskConormalHalfTurnTranslation
import TwoAxisHelicoid.PaperRealizedHolomorphicHeightPair
import Mathlib.Analysis.Complex.OpenMapping
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex Matrix InnerProductSpace
open scoped ContDiff Topology RealInnerProductSpace

/-- A single global choice of sign identifies the imaginary part of the
true analytic height with the axial component of a prescribed geometric
conormal primitive on the whole reflected parameter disk. -/
theorem TrueAxisDiameterParameter.complex_height_differences_are_the_signed_physical_conormal
    {D:Set E3}{m:E3}{t:ℝ}{J:Set ℝ}(h:TrueAxisDiameterParameter D m t J)(R:PhysicalLeafConormalData D)
    {H:ℂ→ℂ}(an:AnalyticOnNhd ℂ H complexUnitDisk)
    (height:∀z∈complexUnitDisk,(H z).re=inner ℝ (h.W (h.forward z)) m):
    ∃σ:ℝ,(σ=1 ∨ σ= -1) ∧ ∀z∈complexUnitDisk,∀w∈complexUnitDisk,
      (H z).im-(H w).im=σ*inner ℝ (coordinateToEuclidean (R.primitive (h.W (h.forward z)))-
        coordinateToEuclidean (R.primitive (h.W (h.forward w)))) m:=by
  let Z:=h.W ∘ h.forward
  let X:=surfaceCartesianEquiv ∘ Z
  let F:=R.primitive ∘ Z
  let V:=R.normal ∘ Z
  let U:=complexUnitDisk
  have maps(z:ℂ)(hz:z∈U):Z z∈D:=by
    change h.W (h.forward z)∈D
    exact (h.chart_agrees ⟨_,h.forward_maps hz⟩) ▸ (h.disk ⟨_,h.forward_maps hz⟩).property
  have diff(z:ℂ)(hz:z∈U):DifferentiableAt ℝ Z z:=(h.forward_physical_geometry hz).1.1.differentiableAt (by norm_num)
  have geo(z:ℂ)(hz:z∈U):(∀i,HarmonicAt (fun w=>X w i) z) ∧ ConformalCoordinateDerivatives X z ∧ Injective (fderiv ℝ X z):=by
    obtain ⟨ha,iso,reg⟩:=h.forward_physical_geometry hz
    obtain ⟨ha',iso'⟩:=euclidean_coordinate_data_of_harmonic_conformal ha iso
    refine ⟨ha',iso',?_⟩
    dsimp only [X]
    rw [fderiv_comp _ surfaceCartesianEquiv.differentiableAt (diff z hz),surfaceCartesianEquiv.fderiv]
    exact surfaceCartesianEquiv.injective.comp reg
  have localZ(z:ℂ)(hz:z∈U):∀ᶠ w in 𝓝 z,coordinateToEuclidean (X w)∈D:=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) (fun w hw=>by simpa only [X,Function.comp_apply,surfaceEuclidean_toCartesian] using maps w hw)
  have xd(z:ℂ)(hz:z∈U):DifferentiableAt ℝ X z:=surfaceCartesianEquiv.differentiableAt.comp z (diff z hz)
  have nrm(z:ℂ)(hz:z∈U):∀v:ℂ,inner ℝ (coordinateToEuclidean (fderiv ℝ X z v)) (V z)=0:=by
    simpa only [V,X,Function.comp_apply,surfaceEuclidean_toCartesian] using R.orthogonal X z _ (xd z hz).hasFDerivAt (localZ z hz)
  have law(z:ℂ)(hz:z∈U):HasFDerivAt F ((-(rawCrossContinuous (surfaceCartesianEquiv (V z)))).comp (fderiv ℝ X z)) z:=by
    simpa only [F,V,X,Function.comp_def,surfaceEuclidean_toCartesian] using R.differential ℂ X z _ (xd z hz).hasFDerivAt (localZ z hz)
  have vc:ContinuousOn V U:=R.continuous_normal.comp (fun z hz=>(diff z hz).continuousAt.continuousWithinAt) maps
  obtain ⟨σ,sgn,analytic⟩:=actual_physical_height_pair_is_analytic_on_ball X geo V F vc (fun z hz=>R.unit _ (maps z hz)) nrm law (surfaceCartesianEquiv m)
  let G:=fun z=>((surfaceCartesianEquiv m ⬝ᵥ X z:ℝ):ℂ)+I*((σ*(surfaceCartesianEquiv m ⬝ᵥ F z):ℝ):ℂ)
  have dot(z:RawSpatialCoordinates):surfaceCartesianEquiv m ⬝ᵥ z=inner ℝ (coordinateToEuclidean z) m:=by
    rw [dotProduct_comm,←disk_cartesian_inner,surfaceEuclidean_toCartesian]
  have re(z:ℂ)(hz:z∈U):(G z-H z).re=0:=by
    simp only [G,add_re,mul_re,I_re,zero_mul,I_im,ofReal_im,mul_zero,add_zero,ofReal_re,sub_re,dot,X,Function.comp_apply,surfaceEuclidean_toCartesian,height z hz,Z,sub_self]
  have isConn:IsConnected U:=isConnected_ball (by norm_num)
  have alg:AnalyticOnNhd ℂ (fun z=>G z-H z) U:=fun z hz=>(analytic z hz).sub (an z hz)
  obtain ⟨b,bc⟩:=alg.eq_const_of_re_eq_const re isOpen_ball isConn
  refine ⟨σ,sgn,?_⟩
  intro z hz w hw
  have eq:=congrArg Complex.im ((bc z hz).trans (bc w hw).symm)
  simp only [G,sub_im,add_im,mul_im,I_re,zero_mul,I_im,one_mul,ofReal_re,ofReal_im,zero_add,dot,F,Function.comp_apply] at eq
  rw [inner_sub_left,mul_sub]
  dsimp only [Z,Function.comp_apply] at eq
  linarith only [eq]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.TrueAxisDiameterParameter.complex_height_differences_are_the_signed_physical_conormal
