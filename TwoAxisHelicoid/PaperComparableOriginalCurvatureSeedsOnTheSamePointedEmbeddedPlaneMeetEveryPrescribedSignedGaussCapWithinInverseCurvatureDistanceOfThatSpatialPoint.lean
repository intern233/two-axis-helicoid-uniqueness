import TwoAxisHelicoid.PaperEveryEntirePointedGeodesicPlaneWithUniformSingleSheetedOriginalTangentGraphsHasAUniqueSignedSpatialNormalTraceOnAllItsMaterial
import TwoAxisHelicoid.PaperEveryGenuinelyLargeCurvatureCoreHasInEachOrientedNormalCapAnActualShortlyReachablePointOfComparableCurvatureOnItsOwnBlowupScale
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold
open scoped Topology Manifold ContDiff RealInnerProductSpace

/-- The uncentered raw distance from a true curvature-normalized center to every fixed genus
core diverges, even if the physical curvature scales themselves do not diverge. -/
theorem a_raw_curvature_zoom_about_a_nonzero_original_spatial_mark_eventually_has_arbitrary_room_beyond_every_rescaled_fixed_core
    (s:PaperSurface)(a b:ℕ→ℝ)(ap:∀i,0<a i)(bp:∀i,0<b i)(shr:Tendsto a atTop (𝓝 0))(zoom:Tendsto (fun i=>b i/a i) atTop atTop)
    (q:ℕ→s.carrier){z:E3}(nz:z≠0)(hit:Tendsto (fun i=>a i • coordinateToEuclidean (s.position (q i))) atTop (𝓝 z)):
    ∀A J:ℝ,∀ᶠ i in atTop,b i*A+J<‖b i • coordinateToEuclidean (s.position (q i))‖:=by
  intro A J
  have sm:Tendsto (fun i=>a i*A+J/(b i/a i)) atTop (𝓝 0):=by simpa only [zero_mul,add_zero] using (shr.mul_const A).add (tendsto_const_nhds.div_atTop zoom)
  filter_upwards [sm.eventually_lt hit.norm (norm_pos_iff.mpr nz)] with i room
  rw [norm_smul,Real.norm_of_nonneg (ap i).le] at room
  have eq:J/(b i/a i)=a i*(J/b i):=by field_simp [(ap i).ne',(bp i).ne']
  rw [eq,←mul_add,mul_lt_mul_iff_right₀ (ap i)] at room
  rw [norm_smul,Real.norm_of_nonneg (bp i).le]
  simpa only [mul_add,mul_div_cancel₀ _ (bp i).ne'] using mul_lt_mul_of_pos_left room (bp i)

/-- Each oriented cap is represented on the actual pointed plane, within a uniform multiple
of the inverse normalized curvature of the prescribed seed. The realizing points retain
comparably curved original material samples along the same ultrafilter. -/
theorem every_signed_gauss_cap_on_a_pointed_plane_is_represented_with_comparably_curved_original_samples_within_a_uniform_inverse_curvature_distance_of_any_seed
    (s:PaperSurface){M:Set E3}(hs:s.image=M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S)(q:ℕ→s.carrier)(b:ℕ→ℝ)(bp:∀i,0<b i)(l:Ultrafilter ℕ)(L:Set E3)(ν:E3→E3):
    let X:=coordinateToEuclidean ∘ s.position
    let W:=fun i (v:s.carrier)=>b i • X v
    let Z:=fun i (v:s.carrier)=>b i • (X v-X (q i))
    let κ:=fun i=>surfaceCurvatureScale (fun v=>b i • s.position v)
    (∀A J:ℝ,∀ᶠ i in (l:Filter ℕ),b i*A+J<‖W i (q i)‖) →
    (L=materialSetTrace l (fun i=>range (Z i))) →
    (∀x∈L,∀w:ℕ→s.carrier,Tendsto (fun i=>Z i (w i)) (l:Filter ℕ) (𝓝 x) →
      Tendsto (fun i=>N (X (w i))) (l:Filter ℕ) (𝓝 (ν x))) →
    ∀ε>0,∃C>0,∃c>0,∀(x:E3)(p:ℕ→s.carrier)(k:ℝ),0<k →
      Tendsto (fun i=>Z i (p i)) (l:Filter ℕ) (𝓝 x) → (∀ᶠ i in (l:Filter ℕ),k≤κ i (p i)) →
      ∀n:E3,‖n‖=1 → ∃y∈L,dist y x≤C/k ∧ dist (ν y) n<ε ∧
        ∃v:ℕ→s.carrier,Tendsto (fun i=>Z i (v i)) (l:Filter ℕ) (𝓝 y) ∧
          ∀ᶠ i in (l:Filter ℕ),c*k<κ i (v i) ∧ HasShortPhysicalPath (W i) (p i) (v i) (C/k):=by
  classical
  intro X W Z κ far support label ε ep
  obtain ⟨A,C,c,_,cp,sp,reach⟩:=every_exterior_large_curvature_seed_realizes_each_prescribed_normal_cap_on_a_short_material_path_at_a_point_of_curvature_comparable_to_the_seed s hs normal hS (ε/2) (half_pos ep)
  refine ⟨C,cp,c,sp,?_⟩
  intro x p k kp xc high n un
  have id(i:ℕ)(v:s.carrier):Z i v=W i v-W i (q i):=smul_sub _ _ _
  have eq(i:ℕ)(w v:s.carrier):dist (Z i w) (Z i v)=dist (W i w) (W i v):=by rw [id,id,dist_sub_right]
  let P:=fun i (v:s.carrier)=>HasShortPhysicalPath (W i) (p i) v (C/k) ∧ dist (N (X v)) n<ε/2 ∧ c*k<κ i v
  have pick:∀ᶠ i in (l:Filter ℕ),∃v:s.carrier,P i v:=by
    filter_upwards [far A (C/k+‖x‖+1),xc.norm.eventually_lt_const (show ‖x‖<‖x‖+1 by linarith),high] with i f close h
    have pp:=kp.trans_le h
    have inv:C/κ i (p i)≤C/k:=div_le_div_of_nonneg_left cp.le kp h
    have room:b i*A+C/κ i (p i)<‖W i (p i)‖:=by
      have tr:=norm_le_norm_add_norm_sub (W i (p i)) (W i (q i))
      rw [←id] at tr
      linarith only [f,close,tr,inv]
    obtain ⟨v,travel,cap,cur⟩:=reach (b i) (bp i) (p i) pp room n un
    exact ⟨v,travel.mono inv,cap,(mul_le_mul_of_nonneg_left h sp.le).trans_lt cur⟩
  let v:=fun i=>if h:∃v:s.carrier,P i v then h.choose else q i
  have data:∀ᶠ i in (l:Filter ℕ),P i (v i):=pick.mono fun i h=>by simpa only [v,dite_eq_left h] using h.choose_spec
  have close:∀ᶠ i in (l:Filter ℕ),dist (Z i (v i)) (Z i (p i))≤C/k:=data.mono fun i h=>(eq i _ _).trans_le h.1.dist_le
  have compact:∀ᶠ i in (l:Filter ℕ),Z i (v i)∈closedBall x (C/k+1):=by
    filter_upwards [close,xc (ball_mem_nhds x zero_lt_one)] with i dist' within
    exact mem_closedBall.mpr ((dist_triangle _ _ _).trans (add_le_add dist' (mem_ball.mp within).le))
  obtain ⟨y,_,yc⟩:=(isCompact_closedBall x (C/k+1)).ultrafilter_le_nhds' (l.map (fun i=>Z i (v i))) compact
  have cv:Tendsto (fun i=>Z i (v i)) (l:Filter ℕ) (𝓝 y):=yc
  have xy:dist y x≤C/k:=le_of_tendsto_of_tendsto (cv.dist xc) tendsto_const_nhds close
  have yl:y∈L:=support.symm ▸ materialSetTrace_contains_marked_limit (Eventually.of_forall (fun i=>mem_range_self (v i))) cv
  have normalLimit:=label y yl v cv
  have Nlow:dist (ν y) n≤ε/2:=le_of_tendsto_of_tendsto (normalLimit.dist tendsto_const_nhds) tendsto_const_nhds (data.mono fun _ h=>h.2.1.le)
  exact ⟨y,yl,xy,Nlow.trans_lt (half_lt_self ep),v,cv,data.mono fun _ h=>⟨h.2.2,h.1⟩⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_raw_curvature_zoom_about_a_nonzero_original_spatial_mark_eventually_has_arbitrary_room_beyond_every_rescaled_fixed_core
#print axioms TwoAxisHelicoid.Paper.every_signed_gauss_cap_on_a_pointed_plane_is_represented_with_comparably_curved_original_samples_within_a_uniform_inverse_curvature_distance_of_any_seed
