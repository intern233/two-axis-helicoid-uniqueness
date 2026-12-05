import TwoAxisHelicoid.PaperEveryTrueHalfspaceLabelOccursOnItsActualRay
import TwoAxisHelicoid.PaperAllActualAxialLabelsRespectTheirHeightSign
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric
open scoped Manifold ContDiff RealInnerProductSpace
/-- Every non-ray ideal label observed in an open halfspace of any raw blowdown must occur on a genuine singular point of the corresponding open axial ray. The distinguished labels are fixed before the choice of scales. -/
theorem no_fill_every_non_ray_ideal_label_off_equator_occurs_at_a_true_signed_axis_singularity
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
      let F:=materialLimitFiber l (fun i q=>a i • coordinateToEuclidean (s.position q)) (d ∘ j)
      ∀(x:E3)(w:RoundEndIdealCircle r),(w:ℂ)∈F x →
        (0< inner ℝ x m → w≠u → ∃t:ℝ,0<t ∧ t • m∈S ∧ (w:ℂ)∈F (t • m) ∧ 0≤g w) ∧
        (inner ℝ x m<0 → w≠v → ∃t:ℝ,0<t ∧ (-t) • m∈S ∧ (w:ℂ)∈F ((-t) • m) ∧ g w≤0):=by

  let _:=S
  obtain ⟨m,g,u,v,axis,ct,gu,gv,all⟩:=no_fill_each_axial_material_label_has_the_sign_of_its_height
    s hs normal hS no horizontal vertical j jp d rp rr atlas core target rad cofinal
  refine ⟨m,g,u,v,axis,ct,gu,gv,?_⟩
  intro a sh l finer P L A origin blow reg hits outside
  obtain ⟨flat,conf,sign⟩:=all a sh finer A origin blow reg hits outside
  have ray:∀(i:ℕ)(t:ℝ),t • m∈range (fun (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)):=by
    intro i t
    have anz: a i≠0:=(A.positive i).ne'
    rcases axis with rfl|rfl
    · obtain ⟨q,eq⟩:=horizontal (t/a i)
      refine ⟨q,?_⟩
      change a i • coordinateToEuclidean (s.position q)=t • e1
      rw [eq]
      apply PiLp.ext;intro k;fin_cases k <;> simp [e1,coordinateToEuclidean]
      field_simp
    · obtain ⟨q,eq⟩:=vertical (t/a i)
      refine ⟨q,?_⟩
      change a i • coordinateToEuclidean (s.position q)=t • e3
      rw [eq]
      apply PiLp.ext;intro k;fin_cases k <;> simp [e3,coordinateToEuclidean]
      field_simp
  have negRay:∀(i:ℕ)(t:ℝ),t • (-m)∈range (fun (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)):=by
    intro i t;simpa only [smul_neg,neg_smul] using ray i (-t)
  have negFlat:IsFlatBlowdownPlane A (-m) 0:=by simpa only [neg_zero] using flat_plane_neg_normal A flat
  have negConf(z:E3)(hz:z∈P):z=inner ℝ z (-m) • (-m):=by
    simpa only [inner_neg_right,smul_neg,neg_smul,neg_neg] using (conf z hz).1
  obtain ⟨nc,un,orth⟩:=original_geometric_normal_in_physical_chart s hs normal
  have allGap:=(raw_entire_gap_single_sheet_with_one_leaf_on_each_connected_subset s horizontal vertical finer sh A blow reg hits outside nc un orth axis flat conf).1
  have mm:inner ℝ m m=1:=by rw [real_inner_self_eq_norm_sq,flat.1,one_pow]
  refine ⟨flat,conf,?_⟩
  intro F x w hw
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
  constructor
  · intro xp neq
    obtain ⟨t,tp,hit⟩:=every_true_halfspace_material_label_occurs_on_positive_axis s hs j jp normal hS no d atlas core rp target rad
      finer sh A origin reg hits outside blow flat (fun z hz=>(conf z hz).1) ray xp hw
    refine ⟨t,tp,?_,hit,(sign t tp).2.2.1 w hit⟩
    by_contra regP
    have hu:=(sign t tp).1
    exact neq (Subtype.ext ((only t tp.ne' regP u hu) hit hu))
  · intro xn neq
    have xp:0< inner ℝ x (-m):=by rw [inner_neg_right];exact neg_pos.mpr xn
    obtain ⟨t,tp,h⟩:=every_true_halfspace_material_label_occurs_on_positive_axis s hs j jp normal hS no d atlas core rp target rad
      finer sh A origin reg hits outside blow negFlat negConf negRay xp hw
    have hit:(w:ℂ)∈F ((-t) • m):=by simpa only [smul_neg,neg_smul] using h
    refine ⟨t,tp,?_,hit,(sign t tp).2.2.2 w hit⟩
    by_contra regP
    have hv:=(sign t tp).2.1
    exact neq (Subtype.ext ((only (-t) (neg_ne_zero.mpr tp.ne') regP v hv) hit hv))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.no_fill_every_non_ray_ideal_label_off_equator_occurs_at_a_true_signed_axis_singularity
