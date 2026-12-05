import TwoAxisHelicoid.PaperTheShortPathBetweenTheTwoActualMacroscopicSpiralsSweepsEveryLatitudeUpToTheirMeasuredSlopeError
import TwoAxisHelicoid.PaperEveryOriginalSampleNearANonzeroSingularityHasOneMacroscopicOppositePairCapturingEveryPointAtEightInnerRadii
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Complex Function Filter Metric Topology Matrix
open scoped Matrix Topology Manifold ContDiff RealInnerProductSpace NNReal

/-- A specified physical connector through one center with controlled speed and normal latitude. -/
def CMNormalLatitudeConnector {S:Type*}[TopologicalSpace S](X F:S→E3)(m:E3)(u w v:S)(D ε:ℝ):Prop:=
  ∃γ:Path u w,∃k:ℝ≥0,(k:ℝ)=D ∧ LipschitzWith k (X ∘ γ) ∧ v∈range γ ∧
    ∀y:ℝ,y∈Icc (-1+ε) (1-ε) → ∃t:unitInterval,inner ℝ (F (γ t)) m=y
/-- The two prescribed, oppositely oriented CM sheets over the same
central polar ray are joined through their own chosen singular core at
the original curvature length. This holds simultaneously on every
central ray for the same pair of macroscopic sheets and the same core. -/
theorem one_specific_pair_of_macroscopic_spirals_at_every_near_singular_sample_has_curvature_scale_connectors_sweeping_all_prescribed_interior_normal_latitudes
    (s:PaperSurface){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    (a:ℕ→ℝ)(ap:∀i,0<a i)(shrink:Tendsto a atTop (𝓝 0))(x:E3)(nz:x≠0)
    (blowup:∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧
      B<surfaceCurvatureScale (fun w=>a i • s.position w) p)
    {n:ℕ}(turns:24≤n)(η ε:ℝ)(ηp:0<η)(ep:0<ε):
    let X:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (s.position p)
    let F:=fun p=>ν (coordinateToEuclidean (s.position p))
    let κ:=fun i=>surfaceCurvatureScale (fun w=>a i • s.position w)
    ∃σ L C U:ℝ,0<σ ∧ σ≤η ∧ 0<L ∧ 1≤C ∧ 0<U ∧ ∀d>0,∀H:ℝ,∃h>0,∀ᶠ i in atTop,∀p:s.carrier,X i p∈ball x h →
      ∃v:s.carrier,∃P:OppositelyOrientedOriginalInterleavingSheets s ν (a i) v (C/κ i v) L n σ,
        HasShortPhysicalPath (X i) p v d ∧ H<κ i v ∧ 0<κ i v ∧
        ∀φ:ℝ,P.first.α+Real.pi≤φ → φ≤P.first.α+2*Real.pi*((n-1:ℕ):ℝ)-Real.pi →
          let A:=coordinateToEuclidean ∘ P.first.T.symm
          let m:=A ![0,0,1]
          let ray:=A ![Real.cos φ,Real.sin φ,0]
          let r:=2*(C/κ i v)
          let z:ℂ:=(Real.log r:ℂ)+(φ:ℂ)*I
          let u:=P.first.Ψ z
          ∃w:s.carrier,X i u=X i v+r • ray+P.first.u z • m ∧ X i w=X i v+r • ray+P.secondHeight (r,φ) • m ∧
            inner ℝ (F u) m*inner ℝ (F w) m<0 ∧ 1-ε≤|inner ℝ (F u) m| ∧ 1-ε≤|inner ℝ (F w) m| ∧
            CMNormalLatitudeConnector (X i) F m u w v (4*(U/κ i v)) ε:=by
  intro X F κ
  let τ:=min 1 ε
  let target:=min η (τ/204800)
  have tpos:0<τ:=lt_min zero_lt_one ep
  have tar:0<target:=lt_min ηp (by positivity)
  have witnesses:=
    every_original_sample_at_a_nonzero_true_singularity_has_an_opposite_pair_with_uniform_capture_of_all_eight_inner_radii s ap shrink x nz blowup turns tar
  dsimp only at witnesses
  rcases witnesses with ⟨σ,L,C,U,sp,sη,sm,ang,lp,cp,up,event⟩
  have b:102400*σ≤τ/2:=by linarith only [sη.trans (min_le_right _ _)]
  have half:102400*σ≤1/2:=by linarith only [b,min_le_left (1:ℝ) ε]
  have non:0≤102400*σ:=by positivity
  have bound:1-ε≤1-2*(102400*σ)^2:=by
    nlinarith only [b,non,min_le_right (1:ℝ) ε,mul_nonneg non (sub_nonneg.mpr half),ep]
  refine ⟨σ,L,C,U,sp,sη.trans (min_le_left _ _),lp,cp,up,?_⟩
  intro d dp H
  obtain ⟨h,hp,ev⟩:=event ν normal d dp (max H (6*C/L))
  refine ⟨h,hp,?_⟩
  filter_upwards [ev] with i family
  intro p pn
  obtain ⟨v,pv,high,kp,⟨P⟩,capture⟩:=family p pn
  refine ⟨v,P,pv,(le_max_left _ _).trans_lt high,kp,?_⟩
  intro φ low upper A m ray r z u
  have size:6*(C/κ i v)≤L:=by
    have large:6*C/L<κ i v:=(le_max_right _ _).trans_lt high
    rw [←mul_div_assoc,div_le_iff₀ kp]
    linarith only [(div_lt_iff₀ lp).mp large]
  obtain ⟨w,first,second,sign,primary,secondary,γ,k,speed,lip,core,sweep⟩:=the_same_short_curve_between_the_two_actual_spiral_sheets_sweeps_all_frame_latitudes_up_to_the_quadratic_slope_error
    s normal (ap i) (div_pos (zero_lt_one.trans_le cp) kp) size turns sp sm ang P ⟨low,upper⟩
    (div_nonneg up.le kp.le) capture
  refine ⟨w,first,second,sign,bound.trans primary,bound.trans secondary,γ,k,speed,lip,core,?_⟩
  exact fun y hy=>sweep y ⟨(by linarith only [hy.1,bound]),hy.2.trans bound⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.one_specific_pair_of_macroscopic_spirals_at_every_near_singular_sample_has_curvature_scale_connectors_sweeping_all_prescribed_interior_normal_latitudes
