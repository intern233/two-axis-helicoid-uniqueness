import TwoAxisHelicoid.PaperEveryCentralRayOfOneUniformlyBufferedAndAlignedCapturedMacroscopicCMSpiralGivesAGenuineNonzeroReturnInTheTrueNormalFiberWithItsFullIntegerRankControlled
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace Matrix
open scoped Matrix Topology RealInnerProductSpace unitInterval
theorem near_every_true_nonzero_singularity_on_any_specified_flat_plane_an_actual_original_spiral_has_uniformly_bounded_full_true_normal_return_rank_after_one_material_turn_at_every_central_phase_of_its_macroscopic_circle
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
          let ξ:=fun θ:ℝ=>(Real.log r:ℂ)+(θ:ℂ)*Complex.I
          ∃p p':s.carrier,((p=w.graph.Ψ (ξ φ) ∧ p'=w.graph.Ψ (ξ (φ+2*Real.pi))) ∨
            (p=w.graph.Ψ (ξ (φ+2*Real.pi)) ∧ p'=w.graph.Ψ (ξ φ))) ∧ inner ℝ (X i p) m < inner ℝ (X i p') m ∧
            ∃g:C(unitInterval,ℝ),g 1=inner ℝ (X i p') m ∧ inner ℝ (X i p) m<g 0 ∧
              (∀t,π (X i p)+t.val • (π (X i p')-π (X i p))+g t • m∈ball (X i p) (8*η*r)∩range (X i)) ∧
              let E:={b:ℝ|inner ℝ (X i p) m<b ∧ b<g 0 ∧ π (X i p)+b • m∈range (X i)}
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
  obtain ⟨fi,card⟩:=rank' φ angle
  obtain ⟨b,e,pair,less,g,last,jump,track,fin,number⟩:=on_every_central_ray_of_the_actual_captured_spiral_one_whole_material_turn_and_a_short_true_planar_closing_segment_produce_a_nonzero_true_normal_return_with_full_integer_rank_bounded_by_the_old_rank s normal (A.positive i) flat.1 w pos thin width ep es frame up down
    (fun u hu re=>⟨(buffer u hu re).1,fun v near'=>( (buffer u hu re).2 v near').1⟩) fi
  exact ⟨b,e,pair,less,g,last,jump,track,fin,number.trans_eq card⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.near_every_true_nonzero_singularity_on_any_specified_flat_plane_an_actual_original_spiral_has_uniformly_bounded_full_true_normal_return_rank_after_one_material_turn_at_every_central_phase_of_its_macroscopic_circle
