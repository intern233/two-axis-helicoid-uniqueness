import TwoAxisHelicoid.PaperTheSameMovingExactNormalFiberOverEveryCompactRegularCentralPlaneRegionHasUnboundedMarkedMultiplicityUniformlyOverTheEntireIdealCircle
import TwoAxisHelicoid.PaperOriginalBoundedLengthPathsRetainIdealAngle
import TwoAxisHelicoid.PaperPrescribedNoFillRoundCollar
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace ENNReal NNReal unitInterval
/-- Without a filling, two arbitrarily large sets of genuinely different
sheets occur on each of the very same exact normal lines. No path between
the two sets with the specified scaled length can stay in the specified
compact regular region, even though their positions can be arbitrarily close. -/
theorem failure_of_the_prescribed_filling_forces_arbitrarily_many_cross_inaccessible_material_sheets_on_every_moving_normal_fiber_of_each_regular_central_plane_piece
    (s:PaperSurface){M:Set E3}(hs:s.image=M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S)
    (no:letI:=S
      ¬∃T:ChartedSpace ℂ (OnePoint M),letI:=T
        IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M))
    {a:ℕ→ℝ}{l:Ultrafilter ℕ}(fine:(l:Filter ℕ)≤atTop)(shr:Tendsto a atTop (𝓝 0))
    {P L:Set E3}(A:BlowdownRegularAtlas s a l P L)(origin:(0:E3)∈P)
    (blow:∀x∈P,∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧
      B<surfaceCurvatureScale (fun q=>a i • s.position q) p)
    (reg:∀x∉P,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V→
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (off:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    {m:E3}(flat:IsFlatBlowdownPlane A m 0)(K C:Set E3)(ck:IsCompact K)(cc:IsCompact C)
    (plane:∀x∈K,inner ℝ x m=0 ∧ x∉P)(avoids:∀x∈C,x∉P)
    {ε:ℝ}(ep:0<ε)(B:ℝ≥0):
    let X:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
    ∃O:Set E3,IsOpen O ∧ K⊆O ∧ ∀n:ℕ,∀ᶠ i in (l:Filter ℕ),∀y∈O,
      ∃F G:Finset ℝ,∃p:F→s.carrier,∃q:G→s.carrier,
        F.card=n ∧ G.card=n ∧ Disjoint F G ∧
        (∀b:F,|b.val|<ε ∧ X i (p b)=y+b.val • m) ∧
        (∀b:G,|b.val|<ε ∧ X i (q b)=y+b.val • m) ∧
        ∀b:F,∀t:G,∀γ:C(unitInterval,s.carrier),γ 0=p b→γ 1=q t→(∀u,X i (γ u)∈C)→
          (B:ℝ≥0∞)<eVariationOn (X i ∘ γ) univ:=by
  classical
  intro X
  let _:=S
  have emb:IsClosedEmbedding (coordinateToEuclidean ∘ s.position):=surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding
  let j:s.carrier≃ₜM:=emb.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hs)
  have jp(q:s.carrier):(j q:E3)=coordinateToEuclidean (s.position q):=rfl
  obtain ⟨d,r,R,rp,rr,atlas,core,target,lim,cofinal⟩:=raw_nonfillable_surface_has_finite_modulus_collar ⟨s,hs⟩ hS no
  obtain ⟨O,op,sub,many⟩:=all_moving_ideal_angles_have_unbounded_multiplicity_on_all_moving_original_normal_fibers_near_a_regular_compact_central_plane_piece s hs normal hS j jp d rp rr atlas target cofinal core lim fine shr A origin blow reg hits off flat K ck plane ep (show 0<r/4 by positivity)
  have sr:=shr.mono_left fine
  have held:=original_rectifiable_paths_in_compact_regular_region_keep_ideal_angle s hs j jp normal hS d atlas core rp target lim A.positive sr cc (fun x h e=>avoids x h (e ▸ origin)) (by
    intro x hx
    obtain ⟨V,nv,B,bd⟩:=reg x (avoids x hx)
    exact ⟨V,nv,B,fine bd⟩) B rp
  let u:RoundEndIdealCircle r:=⟨(r:ℂ),by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos rp]⟩
  let v:RoundEndIdealCircle r:=⟨-(r:ℂ),by rw [norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos rp]⟩
  have apart:dist (u:ℂ) (v:ℂ)=r+r:=by
    change dist (r:ℂ) (-(r:ℂ))=r+r
    rw [dist_eq_norm,sub_neg_eq_add,←Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (add_pos rp rp)]
  refine ⟨O,op,sub,?_⟩
  intro n
  filter_upwards [many n,held] with i count small
  intro y hy
  obtain ⟨F,cf,first⟩:=count y hy u
  obtain ⟨G,cg,last⟩:=count y hy v
  choose p hp using fun b:F=>(first b b.property).2
  choose q hq using fun b:G=>(last b b.property).2
  have distlabel(b:F)(t:G):r<dist (d (j (p b))) (d (j (q t))):=by
    have h₁:dist (d (j (p b))) (u:ℂ)<r/4:=(hp b).2.2
    have h₂:dist (d (j (q t))) (v:ℂ)<r/4:=(hq t).2.2
    have chain:dist (u:ℂ) (v:ℂ)≤dist (d (j (p b))) (u:ℂ)+
        (dist (d (j (p b))) (d (j (q t)))+dist (d (j (q t))) (v:ℂ)):=by
      calc dist (u:ℂ) (v:ℂ)≤dist (u:ℂ) (d (j (p b)))+dist (d (j (p b))) (v:ℂ):=dist_triangle _ _ _
           _≤_:=by rw [dist_comm (u:ℂ) (d (j (p b)))];linarith only [dist_triangle (d (j (p b))) (d (j (q t))) (v:ℂ)]
    linarith only [apart,h₁,h₂,rp,chain]
  have dis:Disjoint F G:=by
    rw [Finset.disjoint_left]
    intro b fb gb
    let h:F:=⟨b,fb⟩
    let t:G:=⟨b,gb⟩
    have eq:X i (p h)=X i (q t):=(hp h).1.trans (hq t).1.symm
    have same:p h=q t:=emb.injective (smul_right_injective E3 (A.positive i).ne' eq)
    have distBad:=distlabel h t
    rw [same,dist_self] at distBad
    linarith only [rp,distBad]
  refine ⟨F,G,p,q,cf,cg,dis,fun b=>⟨(first b b.property).1,(hp b).1⟩,fun b=>⟨(last b b.property).1,(hq b).1⟩,?_⟩
  intro b t γ src dst within
  by_contra! cheap
  have osc:=small γ cheap within 0 1
  rw [src,dst] at osc
  exact (distlabel b t).not_gt osc
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.failure_of_the_prescribed_filling_forces_arbitrarily_many_cross_inaccessible_material_sheets_on_every_moving_normal_fiber_of_each_regular_central_plane_piece
