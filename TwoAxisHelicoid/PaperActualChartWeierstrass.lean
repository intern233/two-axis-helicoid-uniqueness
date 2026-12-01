import TwoAxisHelicoid.PaperHolomorphicTangent
import TwoAxisHelicoid.PaperActualHeightCoefficient
import TwoAxisHelicoid.PaperActualGaussCoefficient

/-! On ANY actual holomorphic chart, the height-plus-Hodge coefficient
and stereographic normal are the measured Weierstrass coefficients. The
Gauss equality includes zeros and poles (using the standard complex
representative, whose value at a pole is irrelevant to meromorphicity). -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Matrix
open scoped Topology Manifold ContDiff RealInnerProductSpace
set_option maxHeartbeats 1800000

theorem oriented_regular_gauss_all {D : ℂ →L[ℝ] E3} {n : E3}
    (hn : ‖n‖=1) (inj : Function.Injective D)
    (cross : ∀ v : ℂ,cross3 n (D v)=D (I*v)) :
    stereoGauss n=nullGauss (fun j=>(D 1 j:ℂ)-I*(D I j:ℂ)) := by
  have hu : cross3 n (D 1)=D I := by simpa only [mul_one] using cross 1
  have hv : cross3 n (D I)= -D 1 := by simpa only [I_mul_I,map_neg] using cross I
  by_cases height : (D 1 2:ℂ)-I*(D I 2:ℂ)≠0
  · exact oriented_normal_stereographic_of_height hn hu hv height
  have zero : (D 1 2:ℂ)-I*(D I 2:ℂ)=0 := not_ne_iff.mp height
  have u2 : D 1 2=0 := by simpa using congrArg Complex.re zero
  have v2 : D I 2=0 := by simpa using congrArg Complex.im zero
  have hu0:=congrArg (fun v : E3=>v 0) hu
  have hu1:=congrArg (fun v : E3=>v 1) hu
  have hv0:=congrArg (fun v : E3=>v 0) hv
  have hv1:=congrArg (fun v : E3=>v 1) hv
  change n 1*D 1 2-n 2*D 1 1=D I 0 at hu0
  change n 2*D 1 0-n 0*D 1 2=D I 1 at hu1
  change n 1*D I 2-n 2*D I 1= -D 1 0 at hv0
  change n 2*D I 0-n 0*D I 2= -D 1 1 at hv1
  rw [u2] at hu0 hu1
  rw [v2] at hv0 hv1
  have n2 : (n 2)^2=1 := by
    by_contra ne
    have e0 : ((n 2)^2-1)*D 1 0=0 := by linear_combination -hv0+n 2*hu1
    have e1 : ((n 2)^2-1)*D 1 1=0 := by linear_combination -hv1-n 2*hu0
    have u0 : D 1 0=0 := (mul_eq_zero.mp e0).resolve_left (sub_ne_zero.mpr ne)
    have u1 : D 1 1=0 := (mul_eq_zero.mp e1).resolve_left (sub_ne_zero.mpr ne)
    have d0 : D 1=0 := by ext j;fin_cases j <;> simp [u0,u1,u2]
    exact one_ne_zero (inj (d0.trans (map_zero D).symm))
  have norm:=norm_coord_sq (WithLp.ofLp n)
  rw [coord_ofLp,hn] at norm
  have n0 : n 0=0 := by nlinarith [sq_nonneg (n 1)]
  have n1 : n 1=0 := by nlinarith [sq_nonneg (n 0)]
  simp [stereoGauss,nullGauss,n0,n1,u2,v2]

theorem paper_maximal_chart_tangent {M : Set E3} {N : E3 → E3}
    {S : ChartedSpace ℂ M} (hS : IsComplexStructureOf M N S)
    (unit : ∀ x∈M,‖N x‖=1) :
    letI:=S
    ∀ c∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M,∀ w∈c.target,∀ v : ℂ,
      cross3 (N (c.symm w)) (fderiv ℝ (fun y=>(c.symm y:E3)) w v)=
        fderiv ℝ (fun y=>(c.symm y:E3)) w (I*v) := by
  let _:=S
  let _:=hS.1
  intro c hc w hw v
  let d:=chartAt ℂ (c.symm w)
  let u : ℂ → ℂ:=d ∘ c.symm
  have hd : d∈atlas ℂ M:=chart_mem_atlas ℂ _
  have src : c.symm w∈d.source:=mem_chart_source ℂ _
  have au : AnalyticAt ℂ u w :=
    (complexAtlas_realized_transition hc (IsManifold.subset_maximalAtlas hd) ⟨hw,src⟩).analyticAt
  have eq : (fun y=>(c.symm y:E3)) =ᶠ[𝓝 w] (fun y=>(d.symm y:E3)) ∘ u := by
    filter_upwards [(c.continuousAt_symm hw).eventually (d.open_source.mem_nhds src)] with y hy
    exact congrArg (fun x : M=>(x:E3)) (d.left_inv hy).symm
  obtain ⟨D,hD,_,orth,len,hor⟩ := hS.2 d hd (u w) (d.map_source src)
  have dn : d.symm (u w)=c.symm w:=d.left_inv src
  have hn : ‖N (d.symm (u w))‖=1:=unit _ (d.symm (u w)).2
  have comp:=hD.comp w (au.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ)
  rw [eq.fderiv_eq (𝕜:=ℝ),comp.fderiv]
  change cross3 (N (c.symm w)) (D (v*deriv u w))=D ((I*v)*deriv u w)
  rw [← dn,oriented_conformal_tangent_complex D hn orth len hor,mul_assoc]

theorem paper_maximal_chart_weierstrass {M : Set E3}
    (hM : IsEmbeddedMinimalPuncturedTorus M) {N : E3 → E3}
    {S : ChartedSpace ℂ M} (hS : IsComplexStructureOf M N S)
    (normal : ContinuousOn N M) (unit : ∀ x∈M,‖N x‖=1) :
    letI:=S
    ∀ c∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M,∀ z∈c.target,
      (∀ v : ℂ,paperHeightDifferentialAmbient (N (c.symm z))
        (fderiv ℝ (fun w=>(c.symm w:E3)) z v)=
        immersionComplexCoefficient ((fun x : M=>WithLp.ofLp (x:E3)) ∘ c.symm) z 2*v) ∧
      stereoGauss (N (c.symm z))=
        immersionGaussMap ((fun x : M=>WithLp.ofLp (x:E3)) ∘ c.symm) z := by
  let _:=S
  let _:=hS.1
  intro c hc z hz
  let X : ℂ → Fin 3 → ℝ:=(fun x : M=>WithLp.ofLp (x:E3)) ∘ c.symm
  have charts : ∀ d∈atlas ℂ M,HarmonicImmersionChart (fun x : M=>WithLp.ofLp (x:E3)) d := by
    intro d hd w hw
    obtain ⟨reg,harm⟩ := paper_induced_atlas_harmonic hM hS normal unit d hd
    exact ⟨fun j=>(harm w hw).1.comp_CLM (ContinuousLinearMap.proj j),(harm w hw).2,(reg w hw).2⟩
  obtain ⟨harm,_,reg⟩ := harmonic_immersion_chart_maximal charts hc z hz
  have diff : DifferentiableAt ℝ X z:=
    (analyticAt_pi_iff.mpr fun j=>_root_.HarmonicAt.analyticAt (harm j)).differentiableAt
  have cross:=paper_maximal_chart_tangent hS unit c hc z hz
  refine ⟨fun v=>actual_height_hodge_coefficient diff (N (c.symm z)) cross v,?_⟩
  let D:=fderiv ℝ (coordinateToEuclidean ∘ X) z
  have dd:=(coordinateToEuclidean.hasFDerivAt.comp z diff.hasFDerivAt).fderiv
  have inj : Function.Injective D := by
    rw [show D=coordinateToEuclidean.comp (fderiv ℝ X z) from dd]
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3=>ℝ)).symm.injective.comp reg
  have coeff (j : Fin 3) : immersionComplexCoefficient X z j=(D 1 j:ℂ)-I*(D I j:ℂ) := by
    have hj:=((ContinuousLinearMap.proj j : (Fin 3→ℝ) →L[ℝ] ℝ).hasFDerivAt.comp z diff.hasFDerivAt).fderiv
    change fderiv ℝ (fun w=>X w j) z=(ContinuousLinearMap.proj j).comp (fderiv ℝ X z) at hj
    unfold immersionComplexCoefficient scalarComplexCoefficient
    rw [hj]
    dsimp only [D]
    rw [dd]
    rfl
  simpa only [immersionGaussMap,← funext coeff] using
    oriented_regular_gauss_all (unit _ (c.symm z).2) inj cross

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.oriented_regular_gauss_all
#print axioms TwoAxisHelicoid.Paper.paper_maximal_chart_tangent
#print axioms TwoAxisHelicoid.Paper.paper_maximal_chart_weierstrass
