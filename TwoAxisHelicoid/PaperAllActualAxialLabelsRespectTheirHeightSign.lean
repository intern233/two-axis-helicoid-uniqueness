import TwoAxisHelicoid.PaperSingularAxialFibersRespectPhysicalEndSigns
import TwoAxisHelicoid.PaperRegularSinglePointHasSingletonMaterialFiber
import TwoAxisHelicoid.PaperEverySingularHeightGapHasOnlySingleLeaves
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric
open scoped Manifold ContDiff RealInnerProductSpace
/-- A single continuous ideal sign function controls all physical points on
both polar rays in every blowdown of the original no-fill two-axis surface,
including points where curvature stays bounded and points where it blows up. -/
theorem no_fill_each_axial_material_label_has_the_sign_of_its_height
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
    ∃(m:E3)(g:RoundEndIdealCircle r→ℝ)(u v:RoundEndIdealCircle r),(m=e1 ∨ m=e3) ∧ Continuous g ∧ 0<g u ∧ g v<0 ∧
      ∀(a:ℕ→ℝ) (_shrinks:Tendsto a atTop (𝓝 0))
    {l:Ultrafilter ℕ} (_finer:(l:Filter ℕ)≤atTop) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L) (_origin:(0:E3)∈S)
    (_blowup:∀ z∈S,∀ V∈𝓝 z,∀ B:ℝ,∀ᶠ n in atTop,∃ p:s.carrier,
      a n • coordinateToEuclidean (s.position p)∈V ∧ B<surfaceCurvatureScale (fun q=>a n • s.position q) p)
    (_regular:∀ z∉S,∃ V∈𝓝 z,∃ B:ℝ,∀ᶠ n in atTop,∀ p:s.carrier,
      a n • coordinateToEuclidean (s.position p)∈V → surfaceCurvatureScale (fun q=>a n • s.position q) p≤B)
    (_hits:∀ z∈L,∀ V∈𝓝 z,∀ᶠ n in atTop,∃ p:s.carrier,a n • coordinateToEuclidean (s.position p)∈V)
    (_outside:∀ z∉L,∃ V∈𝓝 z,∀ᶠ n in atTop,∀ p:s.carrier,a n • coordinateToEuclidean (s.position p)∉V),
      IsFlatBlowdownPlane A m 0 ∧ (∀z∈S,z=inner ℝ z m • m ∧ IsFlatBlowdownPlane A m (inner ℝ z m)) ∧
      ∀t:ℝ,0<t→let F:=materialLimitFiber l (fun i q=>a i • coordinateToEuclidean (s.position q)) (d ∘ j)
        (u:ℂ)∈F (t • m) ∧ (v:ℂ)∈F ((-t) • m) ∧
          (∀w:RoundEndIdealCircle r,(w:ℂ)∈F (t • m) → 0≤g w) ∧
          (∀w:RoundEndIdealCircle r,(w:ℂ)∈F ((-t) • m) → g w≤0):=by
  let _:=S
  have hm:IsEmbeddedMinimalPuncturedTorus M:=⟨s,hs⟩
  have ax:x1Axis⊆M:=by
    rintro _ ⟨t,rfl⟩
    obtain ⟨q,eq⟩:=horizontal t
    rw [←hs];exact ⟨q,congrArg coordinateToEuclidean eq⟩
  have az:x3Axis⊆M:=by
    rintro _ ⟨t,rfl⟩
    obtain ⟨q,eq⟩:=vertical t
    rw [←hs];exact ⟨q,congrArg coordinateToEuclidean eq⟩
  obtain ⟨m,axis,_,all⟩:=no_fill_one_true_axis_contains_every_raw_blowdown_singularity s hs normal hS no horizontal vertical
  obtain ⟨g,u,v,ct,gu,gv,sign⟩:=true_axis_singular_fibers_respect_one_fixed_signed_ideal_division s hm j jp normal hS ax az d rp rr atlas core target rad cofinal axis
  obtain ⟨nc,un,orth⟩:=original_geometric_normal_in_physical_chart s hs normal
  refine ⟨m,g,u,v,axis,ct,gu,gv,?_⟩
  intro a sh l finer P L A origin blow reg hits outside
  obtain ⟨flat,conf⟩:=all a sh finer A origin blow reg hits outside
  refine ⟨flat,conf,?_⟩
  intro t tp F
  have mm:inner ℝ m m=1:=by rw [real_inner_self_eq_norm_sq,flat.1,one_pow]
  obtain ⟨pos,neg,posS,negS⟩:=sign a l finer A.positive sh t tp
  have allGap:=(raw_entire_gap_single_sheet_with_one_leaf_on_each_connected_subset s horizontal vertical finer sh A blow reg hits outside nc un orth axis flat conf).1
  have only(b:ℝ)(bn:b≠0)(notP:b • m∉P)(w:RoundEndIdealCircle r)(hw:(w:ℂ)∈F (b • m)):(F (b • m)).Subsingleton:=by
    obtain ⟨p,lim,_⟩:=hw
    have xl:b • m∈L:=by
      by_contra miss;obtain ⟨W,nw,all⟩:=outside _ miss
      obtain ⟨i,none,hit⟩:=((Filter.Eventually.and (finer all) (lim.eventually nw))).exists
      exact none (p i) hit
    have nzero:b • m≠0:=by
      intro eq;have h:=congrArg (fun z:E3=>inner ℝ z m) eq
      have imp:b=0:=by simpa only [real_inner_smul_left,mm,mul_one,inner_zero_left] using h
      exact bn imp
    have gap:(inner ℝ (b • m) m) • m∉P:=by simpa only [real_inner_smul_left,mm,mul_one] using notP
    have single:=(allGap (b • m) ⟨xl,gap⟩).2
    exact one_regular_sheet_has_subsingleton_actual_material_fiber s hs j jp normal hS d atlas core rp target rad
      finer (sh.mono_left finer) A ⟨xl,notP⟩ nzero (reg _ notP) hits outside single
  refine ⟨pos,neg,?_,?_⟩
  · intro w hw;by_cases p:t • m∈P
    · exact posS (blow _ p) w hw
    · have eq:w=u:=Subtype.ext ((only _ tp.ne' p u pos) hw pos);rw [eq];exact gu.le
  · intro w hw;by_cases p:(-t) • m∈P
    · exact negS (blow _ p) w hw
    · have eq:w=v:=Subtype.ext ((only _ (neg_ne_zero.mpr tp.ne') p v neg) hw neg);rw [eq];exact gv.le
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.no_fill_each_axial_material_label_has_the_sign_of_its_height
