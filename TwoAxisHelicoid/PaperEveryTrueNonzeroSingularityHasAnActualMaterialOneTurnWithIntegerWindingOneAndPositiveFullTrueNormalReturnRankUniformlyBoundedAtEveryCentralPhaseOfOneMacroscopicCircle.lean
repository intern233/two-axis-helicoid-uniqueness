import TwoAxisHelicoid.PaperOneFullTurnOfTheActualSpecifiedOriginalCMSpiralAndItsTruePlanarClosingChordHaveAnActualContinuousArgumentGainingExactlyTwoPiInTheOrderedFrame
import TwoAxisHelicoid.PaperClosingAnActualOriginalSpatialTurnWithASpecifiedTruePlaneHeightTrackProducesAGenuineMaterialPathWhoseEndpointsHaveTheSameTrueProjectionAndStrictlyDifferentHeights
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace Matrix
open scoped Matrix Topology RealInnerProductSpace unitInterval
theorem every_specified_nonzero_singularity_on_a_true_plane_has_one_actual_accessible_macroscopic_spiral_whose_projected_turn_and_own_closing_chord_wind_exactly_once_and_whose_ordered_material_return_has_uniformly_bounded_full_true_normal_rank
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    {a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)(shr:Tendsto a atTop (𝓝 0))
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (sing:∀z∈S,∀V∈𝓝 z,∀K:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧
      K<surfaceCurvatureScale (fun w=>a i • s.position w) p)
    (regular:∀z∉S,∃V∈𝓝 z,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun w=>a i • s.position w) p≤B)
    (hits:∀z∈L,∀V∈𝓝 z,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (miss:∀z∉L,∃V∈𝓝 z,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    {z m:E3}{c:ℝ}(nz:z≠0)(zs:z∈S)(level:inner ℝ z m=c)(flat:IsFlatBlowdownPlane A m c)
    {n:ℕ}(turns:24≤n):
    let X:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (s.position p)
    let κ:=fun i=>surfaceCurvatureScale (fun w=>a i • s.position w)
    ∃η slope R C D C₃ r M:ℝ,0<η ∧ η≤1/64 ∧ 0<slope ∧ 0<R ∧ 1≤C ∧ 8≤D ∧ 0<C₃ ∧
      0<r ∧ r<R/(2*D) ∧ 0<M ∧ ∀θ>0,∀H:ℝ,∃h>0,∀ᶠ i in (l:Filter ℕ),∀p:s.carrier,X i p∈ball z h →
        ∃q:s.carrier,HasShortPhysicalPath (X i) p q θ ∧ H<κ i q ∧ 0<κ i q ∧ C/κ i q<r ∧
        ∃w:OriginalCapturedSpiralGapWitness s (a i) q (C/κ i q) R n slope C D C₃,
          ∃j:ℕ,(j:ℝ)≤M ∧ ∀φ∈Ioo (w.graph.α+Real.pi/2) (w.graph.α+2*Real.pi*((n-1:ℕ):ℝ)-Real.pi/2),
          let π:=fun z:E3=>z-inner ℝ z m • m
          let ξ:=fun t:unitInterval=>(Real.log r:ℂ)+((φ+2*Real.pi*t.val:ℝ):ℂ)*Complex.I
          ∃γ:C(unitInterval,s.carrier),(∀t,γ t=w.graph.Ψ (ξ t)) ∧
            let Z:=fun t:unitInterval=>graphFrameHorizontal w.band.frame (π (X i (γ t)-X i q))
            let B:=fun t:unitInterval=>Z 1+t.val • (Z 0-Z 1)
            (∃u v:C(unitInterval,ℝ),u 1=v 0 ∧ v 1=u 0+2*Real.pi ∧
              ∀t:unitInterval,Z t=(‖Z t‖:ℂ)*Complex.exp ((u t:ℂ)*Complex.I) ∧
                B t=(‖B t‖:ℂ)*Complex.exp ((v t:ℂ)*Complex.I) ∧
                3*r/4<‖Z t‖ ∧ ‖Z t‖<5*r/4 ∧ 3*r/4<‖B t‖ ∧ ‖B t‖<5*r/4) ∧
            ∃p p' e:s.carrier,((p=γ 0 ∧ p'=γ 1) ∨ (p=γ 1 ∧ p'=γ 0)) ∧
              ∃δ:Path p' e,(∀t:unitInterval,π (X i (δ t))=π (X i p')+t.val • (π (X i p)-π (X i p'))) ∧
                π (X i e)=π (X i p) ∧ inner ℝ (X i p) m < inner ℝ (X i e) m ∧
                let E:={h:ℝ|inner ℝ (X i p) m<h ∧ h < inner ℝ (X i e) m ∧ π (X i p)+h • m∈range (X i)}
                E.Finite ∧ Nat.card E≤j:=by
  intro X κ
  obtain ⟨η,slope,R,C,D,C₃,r,M,ep,es,sp,rp,c1,d8,c3,pos,width,mp,all⟩:=every_nonzero_singularity_of_a_flat_level_has_an_accessible_ordered_original_spiral_with_bounded_full_fiber_rank_and_a_proportional_true_transverse_physical_buffer_along_its_entire_fixed_radius_turn s normal finer shr A sing regular hits miss nz zs level flat turns
  refine ⟨η,slope,R,C,D,C₃,r,M,ep,es,sp,rp,c1,d8,c3,pos,width,mp,?_⟩
  intro θ tp H
  obtain ⟨h,hp,samples⟩:=all θ tp H
  refine ⟨h,hp,?_⟩
  filter_upwards [samples] with i choose p near
  obtain ⟨q,path,high,curv,thin,w,frame,buffer,rank⟩:=choose p near
  obtain ⟨j,jm,rank'⟩:=rank
  refine ⟨q,path,high,curv,thin,w,j,jm,?_⟩
  intro φ angle π ξ
  have up:w.graph.α<φ:=by linarith only [angle.1,Real.pi_pos]
  have deq:((n-1:ℕ):ℝ)=(n:ℝ)-1:=by rw [Nat.cast_sub (by omega : 1≤n),Nat.cast_one]
  have down:φ+2*Real.pi<w.graph.α+2*Real.pi*(n:ℝ):=by have h:=angle.2;rw [deq] at h;linarith only [h,Real.pi_pos]
  have small:‖graphFrameHorizontal w.band.frame m‖≤1/32:=by linarith only [frame,es]
  obtain ⟨γ,parameter,degree⟩:=the_actual_true_planar_projection_of_each_central_material_turn_with_its_own_physical_closing_chord_has_continuous_argument_gain_exactly_two_pi_in_the_ordered_frame w flat.1 small pos thin width up down (fun v hv re=>
    (buffer v hv re).1.trans (by nlinarith only [pos,mul_le_mul_of_nonneg_right es pos.le]))
  refine ⟨γ,parameter,?_⟩
  intro Z B
  refine ⟨degree,?_⟩
  obtain ⟨fi,card⟩:=rank' φ angle
  obtain ⟨b,b',pair,_,g,last,jump,track,fin,number⟩:=on_every_central_ray_of_the_actual_captured_spiral_one_whole_material_turn_and_a_short_true_planar_closing_segment_produce_a_nonzero_true_normal_return_with_full_integer_rank_bounded_by_the_old_rank s normal (A.positive i) flat.1 w pos thin width ep es frame up down
    (fun u hu re=>⟨(buffer u hu re).1,fun v near'=>( (buffer u hu re).2 v near').1⟩) fi
  obtain ⟨e,δ,same,height,body⟩:=an_actual_return_height_track_after_one_original_material_turn_closes_that_turn_by_a_genuine_path_and_preserves_its_true_normal_endpoint_rank s (A.positive i) flat.1 (p:=b) (q:=b') g last (fun t=>(track t).2)
  have zero:γ 0=w.graph.Ψ ((Real.log r:ℂ)+(φ:ℂ)*Complex.I):=by simpa [ξ] using parameter 0
  have one:γ 1=w.graph.Ψ ((Real.log r:ℂ)+((φ+2*Real.pi:ℝ):ℂ)*Complex.I):=by simpa [ξ] using parameter 1
  refine ⟨b,b',e,?_,δ,?_,same,height ▸ jump,?_⟩
  · rwa [zero,one]
  · intro t
    let v:=π (X i b)+(unitInterval.symm t).val • (π (X i b')-π (X i b))
    have zeroP(x:E3):inner ℝ (π x) m=0:=by change inner ℝ (x-inner ℝ x m • m) m=0;simp only [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,flat.1,one_pow,mul_one,sub_self]
    have mid:inner ℝ (π (X i b')-π (X i b)) m=0:=by rw [inner_sub_left,zeroP,zeroP,sub_self]
    have horizontal:inner ℝ v m=0:=by dsimp only [v];rw [inner_add_left,zeroP,zero_add,real_inner_smul_left,mid,mul_zero]
    have lift:X i (δ t)=v+g (unitInterval.symm t) • m:=body t
    have drop:π (X i (δ t))=v:=by
      change X i (δ t)-inner ℝ (X i (δ t)) m • m=v
      rw [lift,inner_add_left,horizontal,zero_add,real_inner_smul_left,real_inner_self_eq_norm_sq,flat.1,one_pow,mul_one,add_sub_cancel_right]
    rw [drop]
    change π (X i b)+(1-t.val) • (π (X i b')-π (X i b))=_
    module
  · rw [height];exact ⟨fin,number.trans_eq card⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_specified_nonzero_singularity_on_a_true_plane_has_one_actual_accessible_macroscopic_spiral_whose_projected_turn_and_own_closing_chord_wind_exactly_once_and_whose_ordered_material_return_has_uniformly_bounded_full_true_normal_rank
