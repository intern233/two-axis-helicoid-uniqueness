import TwoAxisHelicoid.PaperAllActualAxialLabelsRespectTheirHeightSign
import TwoAxisHelicoid.PaperEveryMaterialLabelAboveAPlaneReachesTrueAxis
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric
open scoped Manifold ContDiff RealInnerProductSpace
/-- All samples on the far side of any genuine positive or negative flat
level carry the compatible weak ideal sign. Regular and singular points
on the barrier plane itself are included. -/
theorem no_fill_all_material_labels_beyond_a_true_plane_have_the_correct_sign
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
      ∀(b:ℝ),IsFlatBlowdownPlane A m b → ∀(x:E3)(w:RoundEndIdealCircle r),(w:ℂ)∈F x →
        (0<b → b≤ inner ℝ x m → 0≤g w) ∧ (b<0 → inner ℝ x m≤b → g w≤0):=by
  let _:=S
  obtain ⟨m,g,u,v,axis,ct,gu,gv,all⟩:=no_fill_each_axial_material_label_has_the_sign_of_its_height
    s hs normal hS no horizontal vertical j jp d rp rr atlas core target rad cofinal
  refine ⟨m,g,u,v,axis,ct,gu,gv,?_⟩
  intro a sh l finer P L A origin blow reg hits outside
  obtain ⟨flat,conf,sign⟩:=all a sh finer A origin blow reg hits outside
  refine ⟨flat,conf,?_⟩
  intro F b barrier x w hw
  have xl:x∈L:=by
    obtain ⟨p,lim,_⟩:=hw
    by_contra miss;obtain ⟨W,nw,all⟩:=outside _ miss
    obtain ⟨i,none,hit⟩:=((Filter.Eventually.and (finer all) (lim.eventually nw))).exists
    exact none (p i) hit
  by_cases ps:x∈P
  · have eq:= (conf x ps).1
    constructor
    · intro bp hi
      have pos:=((sign _ (bp.trans_le hi)).2.2.1 w)
      exact pos (eq ▸ hw)
    · intro bn lo
      have tp:0< -inner ℝ x m:=neg_pos.mpr (lo.trans_lt bn)
      have low:=(sign _ tp).2.2.2 w
      rw [neg_neg] at low
      exact low (eq ▸ hw)
  constructor
  · intro bp hi
    obtain ⟨t,bt,first⟩:=every_actual_label_above_flat_barrier_occurs_on_normal_axis s hs j jp normal hS no
      d atlas core rp target rad finer sh A origin reg hits outside blow barrier ⟨xl,ps⟩ hi hw
    exact (sign t (bp.trans_le bt)).2.2.1 w first
  · intro bn lo
    have other:=flat_plane_neg_normal A barrier
    have down: -b≤ inner ℝ x (-m):=by rw [inner_neg_right];exact neg_le_neg lo
    obtain ⟨t,bt,first⟩:=every_actual_label_above_flat_barrier_occurs_on_normal_axis s hs j jp normal hS no
      d atlas core rp target rad finer sh A origin reg hits outside blow other ⟨xl,ps⟩ down hw
    have p:0<t:=(neg_pos.mpr bn).trans_le bt
    have f:(w:ℂ)∈F ((-t) • m):=by simpa only [smul_neg,neg_smul] using first
    exact (sign t p).2.2.2 w f
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.no_fill_all_material_labels_beyond_a_true_plane_have_the_correct_sign
