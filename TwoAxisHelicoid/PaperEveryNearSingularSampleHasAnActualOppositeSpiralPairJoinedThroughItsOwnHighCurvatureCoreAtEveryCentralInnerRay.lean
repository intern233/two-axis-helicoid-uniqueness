import TwoAxisHelicoid.PaperOneShortMaterialPathConnectsTheSpecifiedOppositeSpiralSheetPointsOnTheSameInnerRayThroughTheirOwnCapturedCore
import TwoAxisHelicoid.PaperEveryOriginalSampleNearANonzeroSingularityHasOneMacroscopicOppositePairCapturingEveryPointAtEightInnerRadii
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Complex Function Filter Metric Topology Matrix
open scoped Matrix Topology Manifold ContDiff RealInnerProductSpace NNReal

/-- The two prescribed, oppositely oriented CM sheets over the same
central polar ray are joined through their own chosen singular core at
the original curvature length. This holds simultaneously on every
central ray for the same pair of macroscopic sheets and the same core. -/
theorem every_near_singular_sample_has_two_specific_macroscopic_spiral_sheets_joined_on_every_central_inner_ray_through_their_own_core_at_its_curvature_scale
    (s:PaperSurface){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    (a:ℕ→ℝ)(ap:∀i,0<a i)(shrink:Tendsto a atTop (𝓝 0))(x:E3)(nz:x≠0)
    (blowup:∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧
      B<surfaceCurvatureScale (fun w=>a i • s.position w) p)
    {n:ℕ}(turns:24≤n)(η:ℝ)(ηp:0<η):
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
            inner ℝ (F u) m*inner ℝ (F w) m<0 ∧
            ∃γ:Path u w,∃k:ℝ≥0,(k:ℝ)=4*(U/κ i v) ∧ LipschitzWith k (X i ∘ γ) ∧ v∈range γ ∧ ∃t:unitInterval,inner ℝ (F (γ t)) m=0:=by
  intro X F κ
  obtain ⟨σ,L,C,U,sp,sη,sm,ang,lp,cp,up,event⟩:=
    every_original_sample_at_a_nonzero_true_singularity_has_an_opposite_pair_with_uniform_capture_of_all_eight_inner_radii s ap shrink x nz blowup turns ηp
  refine ⟨σ,L,C,U,sp,sη,lp,cp,up,?_⟩
  intro d dp H
  obtain ⟨h,hp,ev⟩:=event ν normal d dp (max H (6*C/L))
  refine ⟨h,hp,?_⟩
  filter_upwards [ev] with i family
  intro p pn
  obtain ⟨v,pv,high,kp,⟨P⟩,capture⟩:=family p pn
  refine ⟨v,P,pv,(le_max_left _ _).trans_lt high,kp,?_⟩
  intro φ low upper
  have size:6*(C/κ i v)≤L:=by
    have large:6*C/L<κ i v:=(le_max_right _ _).trans_lt high
    rw [←mul_div_assoc,div_le_iff₀ kp]
    linarith only [(div_lt_iff₀ lp).mp large]
  exact the_specified_primary_and_interleaved_sheet_points_on_one_inner_ray_are_joined_through_their_own_core_by_a_short_true_equator_crossing_path
    s normal (ap i) (div_pos (zero_lt_one.trans_le cp) kp) size turns sp sm ang P ⟨low,upper⟩
    (div_nonneg up.le kp.le) capture
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_near_singular_sample_has_two_specific_macroscopic_spiral_sheets_joined_on_every_central_inner_ray_through_their_own_core_at_its_curvature_scale
