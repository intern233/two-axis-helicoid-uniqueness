import TwoAxisHelicoid.PaperAtANonzeroTrueAxialSingularityAllOriginalConjugateHeightsVanish
import TwoAxisHelicoid.PaperEverySingularHeightGapHasOnlySingleLeaves
import TwoAxisHelicoid.PaperSingleLeafPhysicalConjugateLipschitz
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace Matrix
open scoped Topology ContDiff Manifold RealInnerProductSpace
/-- On the full nonzero physical axis, all original points converging to
a specified axial point have vanishing conjugate height. Singular centers
use short intrinsic axis access; regular centers admit just one sheet, on
which the exact original axis controls every nearby sample. -/
theorem every_original_material_sample_at_any_nonzero_true_axis_point_has_vanishing_axial_conjugate
    (s:PaperSurface){K:Set s.carrier}(ck:IsCompact K)(Y R:s.carrier→Fin 3→ℝ)
    (law:∀ (p:ℂ→s.carrier)(u:ℂ),p u∉K → DifferentiableAt ℝ (s.position ∘ p) u →
      DifferentiableAt ℝ (Y ∘ p) u ∧ ∀v:ℂ,
        fderiv ℝ (Y ∘ p) u v= -(R (p u) ⨯₃ fderiv ℝ (s.position ∘ p) u v) ∧
        ‖coordinateToEuclidean (fderiv ℝ (Y ∘ p) u v)‖=‖coordinateToEuclidean (fderiv ℝ (s.position ∘ p) u v)‖)
    {N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    (horizontal:∀t:ℝ,(![t,0,0]:Fin 3→ℝ)∈range s.position)(vertical:∀t:ℝ,(![0,0,t]:Fin 3→ℝ)∈range s.position)
    {a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)(shr:Tendsto a atTop (𝓝 0))
    {S P:Set E3}(A:BlowdownRegularAtlas s a l S P)
    (blow:∀x∈S,∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧
      B<surfaceCurvatureScale (fun q=>a i • s.position q) p)
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈P,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉P,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    {m:E3}(axis:m=e1 ∨ m=e3)(flat:IsFlatBlowdownPlane A m 0)
    (conf:∀z∈S,z=inner ℝ z m • m ∧ IsFlatBlowdownPlane A m (inner ℝ z m))
    (t:ℝ)(tn:t≠0)(q:ℕ→s.carrier)
    (cv:Tendsto (fun i=>a i • coordinateToEuclidean (s.position (q i))) (l:Filter ℕ) (𝓝 (t • m))):
    Tendsto (fun i=>inner ℝ m (a i • coordinateToEuclidean (Y (q i)))) (l:Filter ℕ) (𝓝 0):=by
  let z:=t • m
  let X:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (s.position p)
  let V:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (Y p)
  have unit:‖m‖=1:=flat.1
  have lev:inner ℝ z m=t:=by dsimp [z];rw [real_inner_smul_left,real_inner_self_eq_norm_sq,unit,one_pow,mul_one]
  have yn:z≠0:=fun eq=>tn (by rw [←lev,eq,inner_zero_left])
  by_cases sing:z∈S
  · have ft:IsFlatBlowdownPlane A m t:=lev ▸ (conf z sing).2
    have uniq:∀x∈S,inner ℝ x m=t → x=z:=by intro x h hx;simpa only [hx] using (conf x h).1
    exact (all_actual_original_companion_heights_vanish_at_a_nonzero_flat_axial_singularity s ck Y R law normal
      horizontal vertical finer shr A regular hits outside axis t tn (blow z sing) ft uniq).2 q cv
  have inP:z∈P:=by
    by_contra miss
    obtain ⟨U,near,avoid⟩:=outside z miss
    obtain ⟨i,hit,no⟩:=((cv.eventually near).and (finer avoid)).exists
    exact no (q i) hit
  obtain ⟨nc,nu,no⟩:=original_geometric_normal_in_physical_chart s rfl normal
  have localone:=(raw_entire_gap_single_sheet_with_one_leaf_on_each_connected_subset s horizontal vertical finer shr A blow
    regular hits outside nc nu no axis flat conf).1 z ⟨inP,by rwa [lev]⟩
  obtain ⟨r,rp,cmp⟩:=actual_single_leaf_local_companion_lipschitz finer A (x:=z) ⟨inP,sing⟩ yn
    (regular z sing) (hits z inP) _ nc nu no localone.2 shr K ck Y R law
  choose w eq using fun i=>all_scaled_genuine_axes_contain_their_entire_physical_lines s horizontal vertical axis (A.positive i) t
  have exactX(i):X i (w i)=z:=eq i
  have line(h:ℝ):h • m∈s.image:=by
    obtain ⟨p,hp⟩:=all_scaled_genuine_axes_contain_their_entire_physical_lines s horizontal vertical axis zero_lt_one h
    exact ⟨p,by change coordinateToEuclidean (s.position p)=h • m;simpa only [one_smul] using hp⟩
  have along:Tendsto (fun i=>inner ℝ m (V i (w i))) (l:Filter ℕ) (𝓝 0):=by
    apply Metric.tendsto_nhds.mpr
    intro ε ep
    have ray:=original_end_axial_conjugate_vanishes_uniformly_on_every_scaled_axis_away_from_zero s ck Y R
      (fun p u off hd=>let a:=law p u off hd;⟨a.1,fun v=>(a.2 v).1⟩) m unit line A.positive (shr.mono_left finer) (abs_pos.mpr tn) ep
    filter_upwards [ray] with i b
    simpa only [Real.dist_eq,sub_zero] using b t le_rfl (w i) (eq i)
  have dx:Tendsto (fun i=>dist (X i (q i)) z) (l:Filter ℕ) (𝓝 0):=by simpa only [X,z,dist_self] using cv.dist (tendsto_const_nhds (x:=t • m))
  have near:∀ᶠ i in (l:Filter ℕ),dist (V i (q i)) (V i (w i))≤2*dist (X i (q i)) z:=by
    filter_upwards [cmp,dx.eventually_lt_const rp] with i good bound
    have h:=good (q i) (w i) bound (by change dist (X i (w i)) z<r;rwa [exactX,dist_self])
    change dist (V i (q i)) (V i (w i))≤2*dist (X i (q i)) (X i (w i)) at h
    rwa [exactX] at h
  have dv:Tendsto (fun i=>V i (q i)-V i (w i)) (l:Filter ℕ) (𝓝 0):=by
    apply squeeze_zero_norm' _ (show Tendsto (fun i=>2*dist (X i (q i)) z) _ (𝓝 0) from by simpa only [mul_zero] using dx.const_mul 2)
    simpa only [←dist_eq_norm] using near
  have rel:=((innerSL ℝ m).continuous.tendsto 0).comp dv
  have d:Tendsto (fun i=>inner ℝ m (V i (q i))-inner ℝ m (V i (w i))) (l:Filter ℕ) (𝓝 0):=by
    simpa only [Function.comp_def,innerSL_apply_apply,inner_sub_right,inner_zero_right] using rel
  simpa only [sub_add_cancel,zero_add] using d.add along
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_original_material_sample_at_any_nonzero_true_axis_point_has_vanishing_axial_conjugate

