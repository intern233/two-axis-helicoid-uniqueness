import TwoAxisHelicoid.PaperTheMeasuredNormalOfAnyTrueMaterialCartesianGraphInARigidFrameHasQuantitativeVerticalComponentFromItsActualSlope
import TwoAxisHelicoid.PaperTheOppositelyOrientedOriginalSecondSheetHasAnArbitrarilySmallCartesianSlopeOnItsEntireCentralBand
import TwoAxisHelicoid.PaperTheOppositelyOrientedSecondRawSheetHasAnActualContinuousMaterialParametrizationOverTheWholePolarStrip
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Complex Function Filter Metric Topology Matrix
open scoped Matrix Topology Manifold ContDiff RealInnerProductSpace

/-- The second sheet has a quantitative true normal bound at every
central radius and central angle, including its inner testing circle. -/
theorem the_measured_normal_of_the_interleaved_secondary_spiral_has_a_nearly_unit_absolute_vertical_component_throughout_its_actual_central_band
    (s:PaperSurface){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    {a:ℝ}(ap:0<a){q:s.carrier}{ℓ L σ:ℝ}{n:ℕ}
    (lp:0<ℓ)(turns:1≤n)(sp:0<σ)(small:102400*σ≤1)
    (P:OppositelyOrientedOriginalInterleavingSheets s ν a q ℓ L n σ)
    {r φ:ℝ}(inside:2*ℓ≤r)(outer:3*r≤L)
    (direction:P.first.α+Real.pi≤φ ∧ φ≤P.first.α+2*Real.pi*((n-1:ℕ):ℝ)-Real.pi):
    let X:=fun p=>a • coordinateToEuclidean (s.position p)
    let A:=coordinateToEuclidean ∘ P.first.T.symm
    let m:=A ![0,0,1]
    let d:=A ![Real.cos φ,Real.sin φ,0]
    ∀p:s.carrier,X p=X q+r • d+P.secondHeight (r,φ) • m →
      1-2*(102400*σ)^2≤|inner ℝ (ν (coordinateToEuclidean (s.position p))) m|:=by
  intro X A m d p point
  let z:ℂ:=(r:ℂ)*Complex.exp ((φ:ℂ)*I)
  let xy:=centralMaterialPolarInverse φ
  let u:=P.secondHeight ∘ xy
  let D:=ball z (r/4)
  let G:=P.first
  let strip:=otherHalfBandStrip ((3/4:ℝ)*ℓ) ((7/12:ℝ)*L) (G.α+Real.pi/2) (G.α+2*Real.pi*((n-1:ℕ):ℝ)-Real.pi/2)
  have rp:0<r:=by linarith
  obtain ⟨ctr,_,inv,quant⟩:=a_cartesian_disk_about_a_central_original_spiral_ray_has_a_quantified_continuous_polar_inverse φ rp
  change xy z=(r,φ) at ctr
  change ∀w∈D,3*r/4<(xy w).1 ∧ (xy w).1<5*r/4 ∧ |(xy w).2-φ|<Real.pi/2 at quant
  have spatial(w:ℂ)(hw:w∈D):xy w∈strip:=by
    obtain ⟨lo,hi,angle⟩:=quant w hw
    exact ⟨⟨by linarith only [lo,inside,lp],by linarith only [hi,outer,rp]⟩,
      ⟨by linarith only [(abs_lt.mp angle).1,direction.1],by linarith only [(abs_lt.mp angle).2,direction.2]⟩⟩
  have recons(w:ℂ):otherHalfBandMap ((xy w).1,(xy w).2,u w)=euclideanGraph u w:=by
    have h:spatialGraphProjection 0 1 (otherHalfBandMap ((xy w).1,(xy w).2,u w))=w:=
      (spatialGraphProjection_otherHalfBandMap _).trans (inv w)
    have re:=congrArg Complex.re h
    have im:=congrArg Complex.im h
    ext k
    fin_cases k
    · simpa [spatialGraphProjection,otherHalfBandMap,euclideanGraph] using re
    · simpa [spatialGraphProjection,otherHalfBandMap,euclideanGraph] using im
    · rfl
  obtain ⟨ψ,_,data,_,_⟩:=the_second_oppositely_oriented_sheet_is_an_actual_continuous_material_parametrization_on_the_whole_strip ap P
  let Z:=fun v=>G.T (a • s.position v-a • s.position q)
  have reps(w:ℂ)(hw:w∈D):Z (ψ (xy w))=euclideanGraph u w:=(data _ (spatial w hw)).2.1.trans (recons w)
  have center:z∈D:=mem_ball_self (by positivity)
  have atCenter:=reps z center
  have geo:Z (ψ (r,φ))=otherHalfBandMap (r,φ,P.secondHeight (r,φ)):=by
    have h:=(data _ (spatial z center)).2.1
    change Z (ψ (xy z))=otherHalfBandMap ((xy z).1,(xy z).2,P.secondHeight (xy z)) at h
    rwa [ctr] at h
  have eq:= (each_original_material_polar_frame_has_unit_physical_directions_and_exact_radial_reconstruction G.T G.graph.orthogonal φ).2.2.2.2 geo
  have space:X (ψ (r,φ))=X q+r • d+P.secondHeight (r,φ) • m:=by simpa only [map_smul] using eq
  have inject:Injective X:=(Homeomorph.smulOfNeZero a ap.ne').injective.comp (surfaceCartesianEquiv.symm.injective.comp s.closedEmbedding.injective)
  have same:ψ (r,φ)=p:=inject (space.trans point.symm)
  rw [ctr,same] at atCenter
  obtain ⟨smooth,_,bounds⟩:=the_whole_central_band_of_the_oppositely_oriented_actual_second_sheet_has_small_cartesian_slope normal ap lp turns sp small P inside outer direction
  apply the_vertical_component_of_the_measured_normal_of_a_framed_cartesian_material_graph_is_controlled_by_its_actual_slope s normal a ap G.T G.graph.orthogonal q u z smooth (102400*σ) (by positivity) bounds _ p atCenter
  filter_upwards [ball_mem_nhds z (by positivity : 0<r/4)] with w hw
  exact ⟨ψ (xy w),reps w hw⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_measured_normal_of_the_interleaved_secondary_spiral_has_a_nearly_unit_absolute_vertical_component_throughout_its_actual_central_band
