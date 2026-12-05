import TwoAxisHelicoid.PaperOneRawBlowdownSeparatesTheEntireIdealCircleIntoItsTwoTrueSingularPoleFibers
import TwoAxisHelicoid.PaperTheEntireParallelPlaneHasExactlyItsSingularMaterialAreaLabels
import Mathlib.Topology.Separation.Connected
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Metric Filter Topology Complex MeasureTheory Function
open scoped Topology Manifold ContDiff ENNReal RealInnerProductSpace
/-- A single sequence of physical dilations of a hypothetical nonfillable two-axis
surface displays two parallel entire planes at unit signed heights. At *every* point on
each plane, the exact marks with divergent actual joint area are given by one closed signed
arc. The common marks are precisely the two transverse physical ray ends. -/
theorem no_fill_one_original_blowdown_has_exact_signed_material_area_labels_across_both_entire_unit_planes
    (s:PaperSurface) {M:Set E3} (hs:s.image=M) {N:E3→E3} (normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S)
    (no:letI:=S
      ¬∃T:ChartedSpace ℂ (OnePoint M),letI:=T
        IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M))
    (horizontal:∀t:ℝ,(![t,0,0]:Fin 3→ℝ)∈range s.position)
    (vertical:∀t:ℝ,(![0,0,t]:Fin 3→ℝ)∈range s.position)
    (j:s.carrier≃ₜM)(jp:∀q,(j q:E3)=coordinateToEuclidean (s.position q))
    (d:OpenPartialHomeomorph M ℂ){r R:ℝ}(rp:0<r)(rr:r<R)
    (atlas:letI:=S;d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M)
    (core:IsCompact d.sourceᶜ)(target:d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R})
    (rad:Tendsto (fun x=>‖d x‖) (cocompact M) (𝓝 r))
    (cofinal:∀K:Set M,IsCompact K→∃t>r,∀z:ℂ,r<‖z‖→‖z‖<t→d.symm z∉K):
    ∃(m n:E3)(Γ:ℝ→M)(u v:RoundEndIdealCircle r),
      ((m=e1 ∧ n=e3) ∨ (m=e3 ∧ n=e1)) ∧ (∀t,(Γ t:E3)=t • n) ∧
      Tendsto (d ∘ Γ) atTop (𝓝 (u:ℂ)) ∧ Tendsto (fun t=>d (Γ (-t))) atTop (𝓝 (v:ℂ)) ∧ u≠v ∧
      ∃(a:ℕ→ℝ)(S L:Set E3)(l:Ultrafilter ℕ)(A:BlowdownRegularAtlas s a l S L),
      Tendsto a atTop (𝓝 0) ∧ (l:Filter ℕ)≤atTop ∧ (0:E3)∈S ∧
    (∀ z∈S,∀ V∈𝓝 z,∀ B:ℝ,∀ᶠ n in atTop,∃ p:s.carrier,
      a n • coordinateToEuclidean (s.position p)∈V ∧ B<surfaceCurvatureScale (fun q=>a n • s.position q) p) ∧
    (∀ z∉S,∃ V∈𝓝 z,∃ B:ℝ,∀ᶠ n in atTop,∀ p:s.carrier,
      a n • coordinateToEuclidean (s.position p)∈V → surfaceCurvatureScale (fun q=>a n • s.position q) p≤B) ∧
    (∀ z∈L,∀ V∈𝓝 z,∀ᶠ n in atTop,∃ p:s.carrier,a n • coordinateToEuclidean (s.position p)∈V) ∧
    (∀ z∉L,∃ V∈𝓝 z,∀ᶠ n in atTop,∀ p:s.carrier,a n • coordinateToEuclidean (s.position p)∉V) ∧ IsFlatBlowdownPlane A m 0 ∧ m∈S ∧ -m∈S ∧
      let F:=materialLimitFiber l (fun i q=>a i • coordinateToEuclidean (s.position q)) (d ∘ j)
      ∃g:RoundEndIdealCircle r→ℝ,Continuous g ∧ (∀w,g w=0 ↔ w=v ∨ w=u) ∧
      (∀w:RoundEndIdealCircle r,((w:ℂ)∈F m ↔ 0≤g w) ∧ ((w:ℂ)∈F (-m) ↔ g w≤0)) ∧
      F m∪F (-m)=sphere 0 r ∧ F m∩F (-m)={(u:ℂ),(v:ℂ)} ∧
      let C:=fun (w:RoundEndIdealCircle r)(y:E3)=>∀V∈𝓝 (w:ℂ),y∈areaConcentrationSet
        (s.rescaledAreaFrom {q:s.carrier|j q∈d.source ∧ d (j q)∈V} a) (l:Filter ℕ)
      ∀w:RoundEndIdealCircle r,∀y:E3,(inner ℝ m y=1 → (C w y ↔ 0≤g w)) ∧
          (inner ℝ m y= -1 → (C w y ↔ g w≤0)):=by
  obtain ⟨m,n,Γ,u,v,axes,ray,up,down,uv,a,P,L,l,A,sh,fine,org,blow,reg,hits,outside,flat,sp,sn,g,cg,zeros,sg,cover,pair⟩:=
    no_fill_one_raw_blowdown_realizes_the_entire_ideal_circle_exactly_at_two_opposite_singular_poles s hs normal hS no horizontal vertical j jp d rp rr atlas core target rad cofinal
  let F:=materialLimitFiber l (fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)) (d ∘ j)
  have mn:m≠0:=by intro eq;have h:=flat.1;rw [eq,norm_zero] at h;norm_num at h
  have mm:inner ℝ m m=1:=by rw [real_inner_self_eq_norm_sq,flat.1];norm_num
  have joined(w:ℂ)(hw:w∈({(u:ℂ),(v:ℂ)}:Set ℂ)):w∈F m ∧ w∈F (-m):=by
    change w∈F m∩F (-m);rw [show F m∩F (-m)={(u:ℂ),(v:ℂ)} from pair];exact hw
  have hu:=joined u (by simp)
  have hv:=joined v (by simp)
  have diff:(u:ℂ)≠(v:ℂ):=fun h=>uv (Subtype.ext h)
  have info(t:E3)(nz:t≠0)(st:t∈P):=raw_nonzero_singular_point_has_compact_connected_material_ideal_fiber s j jp d core rad a A.positive sh l fine nz (blow t st)
  have many(t:E3)(nz:t≠0)(st:t∈P)(ut:(u:ℂ)∈F t)(vt:(v:ℂ)∈F t):
      ∃w:RoundEndIdealCircle r,(w:ℂ)∈F t ∧ (w:ℂ)∉({(u:ℂ),(v:ℂ)}:Set ℂ):=by
    have big: (F t).Infinite:=(info t nz st).2.1.isPreconnected.infinite_of_nontrivial ⟨u,ut,v,vt,diff⟩
    obtain ⟨w,hw,miss⟩:=big.exists_notMem_finite ((finite_singleton (v:ℂ)).insert (u:ℂ))
    exact ⟨⟨w,mem_sphere_zero_iff_norm.mp ((info t nz st).2.2 hw)⟩,hw,miss⟩
  obtain ⟨wp,wpF,wpO⟩:=many _ mn sp hu.1 hv.1
  obtain ⟨wn,wnF,wnO⟩:=many _ (neg_ne_zero.mpr mn) sn hu.2 hv.2
  have exclude(w:RoundEndIdealCircle r)(p:(w:ℂ)∈F m)(n:(w:ℂ)∈F (-m)):(w:ℂ)∈({(u:ℂ),(v:ℂ)}:Set ℂ):=by
    rw [←show F m∩F (-m)={(u:ℂ),(v:ℂ)} from pair];exact ⟨p,n⟩
  have area(t:E3)(nz:t≠0)(st:t∈P)(p:RoundEndIdealCircle r)(miss:(p:ℂ)∉F t)(ut:(u:ℂ)∈F t)(vt:(v:ℂ)∈F t):=
    singular_material_fiber_is_exactly_the_area_label_set_over_its_entire_parallel_plane s hs j jp normal hS d atlas core rp rr target rad cofinal
      a A.positive sh l fine A org blow reg hits outside m flat nz st p u v miss ut vt uv
  have positive:=area _ mn sp wn (fun h=>wnO (exclude wn h wnF)) hu.1 hv.1
  have negative:=area _ (neg_ne_zero.mpr mn) sn wp (fun h=>wpO (exclude wp wpF h)) hu.2 hv.2
  refine ⟨m,n,Γ,u,v,axes,ray,up,down,uv,a,P,L,l,A,sh,fine,org,blow,reg,hits,outside,flat,sp,sn,g,cg,zeros,sg,cover,pair,?_⟩
  intro C w y
  exact ⟨fun h=>(positive w y (h.trans mm.symm)).symm.trans (sg w).1,fun h=>
    (negative w y (by rw [inner_neg_right,mm];exact h)).symm.trans (sg w).2⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.no_fill_one_original_blowdown_has_exact_signed_material_area_labels_across_both_entire_unit_planes
