import TwoAxisHelicoid.PaperTwoShortMeasuredMaterialPathsFromOneSeedAdmitASingleLipschitzConcatenationRunningThroughThatSeed
import TwoAxisHelicoid.PaperTheTwoTrueRadialSheetsCanBothBeReachedFromTheirCommonCurvatureCoreWithLinearPhysicalCost
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Complex Function Filter Metric Topology Matrix
open scoped Matrix Topology Manifold ContDiff RealInnerProductSpace NNReal

/-- The endpoints lie on the specified opposite sheets over exactly the
same inner ray. The full path through their own curvature core has bounded
physical speed and crosses the equator of that very graph frame. -/
theorem the_specified_primary_and_interleaved_sheet_points_on_one_inner_ray_are_joined_through_their_own_core_by_a_short_true_equator_crossing_path
    (s:PaperSurface){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    {a:ℝ}(ap:0<a){q:s.carrier}{ℓ L σ:ℝ}{n:ℕ}
    (lp:0<ℓ)(room:6*ℓ≤L)(turns:24≤n)(sp:0<σ)(small:102400*σ≤1)
    (angular:2*Real.pi*(n:ℝ)*σ≤1/100)
    (P:OppositelyOrientedOriginalInterleavingSheets s ν a q ℓ L n σ)
    {φ:ℝ}(direction:P.first.α+Real.pi≤φ ∧ φ≤P.first.α+2*Real.pi*((n-1:ℕ):ℝ)-Real.pi)
    {cap:ℝ}(cp:0≤cap)(capture:∀w:s.carrier,dist (a • coordinateToEuclidean (s.position w)) (a • coordinateToEuclidean (s.position q))<8*ℓ →
      HasShortPhysicalPath (fun v=>a • coordinateToEuclidean (s.position v)) q w cap):
    let X:=fun v=>a • coordinateToEuclidean (s.position v)
    let F:=fun v=>ν (coordinateToEuclidean (s.position v))
    let A:=coordinateToEuclidean ∘ P.first.T.symm
    let m:=A ![0,0,1]
    let d:=A ![Real.cos φ,Real.sin φ,0]
    let z:ℂ:=(Real.log (2*ℓ):ℂ)+(φ:ℂ)*I
    let u:=P.first.Ψ z
    ∃w:s.carrier, X u=X q+(2*ℓ) • d+P.first.u z • m ∧
      X w=X q+(2*ℓ) • d+P.secondHeight (2*ℓ,φ) • m ∧
      inner ℝ (F u) m*inner ℝ (F w) m<0 ∧
      ∃γ:Path u w,∃k:ℝ≥0,(k:ℝ)=4*cap ∧ LipschitzWith k (X ∘ γ) ∧ q∈range γ ∧
        ∃t:unitInterval,inner ℝ (F (γ t)) m=0:=by
  intro X F A m d z u
  have fit:ℓ<(7/12:ℝ)*L:=by linarith
  have dir:φ∈Ioo (P.first.α+Real.pi/2) (P.first.α+2*Real.pi*((n-1:ℕ):ℝ)-Real.pi/2):=by constructor <;> linarith only [direction.1,direction.2,Real.pi_pos]
  obtain ⟨_,_,_,v,geometry⟩:=all_macroscopic_opposite_original_sheets_have_true_continuous_radial_sections_with_a_uniform_primary_normal_angle
    s normal ap lp fit turns sp.le (by linarith only [small]) P φ dir
  have openR:2*ℓ∈Ioo ((3/4:ℝ)*ℓ) ((7/12:ℝ)*L):=by constructor <;> linarith only [lp,room]
  have g:=geometry (2*ℓ) openR
  obtain ⟨v',paths⟩:=both_actual_oppositely_oriented_material_radial_sections_are_shortly_accessible_from_the_same_captured_curvature_core
    s normal ap lp room turns sp small angular P direction capture
  have closedR:2*ℓ∈Icc (2*ℓ) (L/3):=⟨le_rfl,by linarith only [room]⟩
  obtain ⟨first,second,pu,pw⟩:=paths (2*ℓ) closedR
  have inj:Injective X:=(Homeomorph.smulOfNeZero a ap.ne').injective.comp (surfaceCartesianEquiv.symm.injective.comp s.closedEmbedding.injective)
  have same:v' (2*ℓ)=v (2*ℓ):=inj (second.trans g.2.2.2.2.2.1.symm)
  rw [same] at pw
  have len:2*max cap (2*(2*ℓ-2*ℓ))=2*cap:=by rw [sub_self,mul_zero,max_eq_left cp]
  rw [len] at pu pw
  have opposite:inner ℝ (F u) m*inner ℝ (F (v (2*ℓ))) m<0:=g.2.2.2.2.2.2.2
  refine ⟨v (2*ℓ),first,g.2.2.2.2.2.1,opposite,?_⟩
  obtain ⟨γ,k,hk,lk⟩:=pu.reversed
  obtain ⟨η,j,hj,lj⟩:=pw
  obtain ⟨C,e,speed⟩:=the_actual_concatenation_of_two_surface_paths_of_bounded_physical_speed_has_at_most_twice_that_speed X γ η hk hj lk lj
  let α:=γ.trans η
  have core:q∈range α:=Path.trans_range γ η ▸ Or.inl γ.target_mem_range
  refine ⟨α,C,by linarith,speed,core,?_⟩
  let f:=fun v=>inner ℝ (F v) m
  have nf:Continuous F:=normal.continuous.comp_continuous (coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous) (fun p=>⟨p,rfl⟩)
  have continuous:Continuous f:=nf.inner continuous_const
  have minus:f u<0 ∧ 0<f (v (2*ℓ)) ∨ 0<f u ∧ f (v (2*ℓ))<0:=by
    rcases mul_neg_iff.mp opposite with h|h
    · exact Or.inr h
    · exact Or.inl h
  rcases minus with h|h
  · obtain ⟨_,⟨t,rfl⟩,eq⟩:=(isPreconnected_range α.continuous).intermediate_value α.source_mem_range α.target_mem_range continuous.continuousOn (show 0∈Icc (f u) (f (v (2*ℓ))) from ⟨h.1.le,h.2.le⟩)
    exact ⟨t,eq⟩
  · obtain ⟨_,⟨t,rfl⟩,eq⟩:=(isPreconnected_range α.continuous).intermediate_value α.target_mem_range α.source_mem_range continuous.continuousOn (show 0∈Icc (f (v (2*ℓ))) (f u) from ⟨h.2.le,h.1.le⟩)
    exact ⟨t,eq⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_specified_primary_and_interleaved_sheet_points_on_one_inner_ray_are_joined_through_their_own_core_by_a_short_true_equator_crossing_path
