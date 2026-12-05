import TwoAxisHelicoid.PaperTheTangentNormalAndAllNearbyActualMaterialNormalsOfAnySmoothImmersedSecondaryLeafParameterAreDeterminedByItsGenuineCenteredDiskGerms
import TwoAxisHelicoid.PaperUniformSeedNeighborhood
import TwoAxisHelicoid.PaperScaledPhysicalChart
import TwoAxisHelicoid.PaperSmoothPhysicalChartNormal
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold
open scoped ContDiff Manifold Topology RealInnerProductSpace
theorem centered_original_dilation_has_a_genuine_smooth_immersed_chart_with_the_original_material_normal
    {s:PaperSurface}{N:s.carrier→E3}(orth:∀p v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) p) v)) (N p)=0)
    (o p:s.carrier){t:ℝ}(tp:0<t):
    let e:=chartAt ℂ p
    let Z:=fun v=>coordinateToEuclidean (centeredCurvatureDilation s.position o t v)
    ContDiffAt ℝ ∞ (Z ∘ e.symm) (e p) ∧ Injective (fderiv ℝ (Z ∘ e.symm) (e p)) ∧
    ∀w,inner ℝ (fderiv ℝ (Z ∘ e.symm) (e p) w) (N p)=0 := by
  intro e Z
  let X:=fun v=>t • coordinateToEuclidean (s.position v)
  have expr:Z ∘ e.symm=fun z=>X (e.symm z)-X o:=by
    funext z;dsimp only [Z,X,Function.comp_apply,centeredCurvatureDilation];rw [map_smul,map_sub,smul_sub]
  obtain ⟨sm,im,norm⟩:=scaled_original_surface_smooth_normal_chart s orth tp p
  have d:fderiv ℝ (Z ∘ e.symm) (e p)=fderiv ℝ (X ∘ e.symm) (e p):=by
    rw [expr];exact ((sm.differentiableAt (by simp)).hasFDerivAt.sub_const (X o)).fderiv
  exact ⟨expr ▸ sm.sub contDiffAt_const,d ▸ im,d ▸ norm⟩
/-- Uniformity holds on compact parts of immersed parameters, including at
different parameter values over one physical point. -/
theorem RegularCenteredMaterialTrack.original_tangent_planes_approach_the_parameter_tangent_planes_uniformly_on_every_compact_parameter_set
    {s:PaperSurface}{q:ℕ→s.carrier}{b:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)(bp:∀i,0<b i)
    {ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν){F:ℂ→Fin 3→ℝ}{Ω K:Set ℂ}(ck:IsCompact K)(sub:K⊆Ω)
    (track:RegularCenteredMaterialTrack q b l (coordinateToEuclidean ∘ F) Ω)
    (geom:∀z∈Ω,ContDiffAt ℝ ∞ F z ∧ Injective (fderiv ℝ F z)):
    let Z:=fun i v=>coordinateToEuclidean (centeredCurvatureDilation s.position (q i) (b i) v)
    let X:=coordinateToEuclidean ∘ F
    let V:=euclideanUnitChartNormal F
    let N:=ν ∘ coordinateToEuclidean ∘ s.position
    ∀ε>0,∃δ>0,∀ᶠ i in (l:Filter ℕ),∀w∈K,∀p:s.carrier,dist (Z i p) (X w)<δ → coreNormalDistance (N p) (V w)<ε := by
  intro Z X V N ε ep
  let _:Nonempty s.carrier:=⟨q 0⟩
  let J:=fun w:ℂ=>(X w,w)
  let T:=fun (i:ℕ) (v:s.carrier × ℂ)=>(Z i v.1,v.2)
  let P:=fun (_:ℕ) (v:s.carrier × ℂ)=>coreNormalDistance (N v.1) (V v.2)<ε
  have cc:ContinuousOn X K:=fun w iw=>(coordinateToEuclidean.continuous.continuousAt.comp (geom w (sub iw)).1.continuousAt).continuousWithinAt
  have compact:IsCompact (J '' K):=ck.image_of_continuousOn (cc.prodMk continuousOn_id)
  have seq(y:E3 × ℂ)(inK:y∈J '' K)(p:ℕ→s.carrier × ℂ)(conv:Tendsto (fun i=>T i (p i)) (l:Filter ℕ) (𝓝 y)):∀ᶠ i in (l:Filter ℕ),P i (p i):=by
    obtain ⟨w,iw,rfl⟩:=inK
    obtain ⟨spatial,param⟩:=(Prod.tendsto_iff _ _).mp conv
    have cv:ContinuousAt V w:=(smooth_actual_chart_unit_normal (geom w (sub iw)).1 (geom w (sub iw)).2).continuousAt
    obtain ⟨h,hp,angle⟩:=track.original_normals_near_a_smooth_parameter_approach_its_own_unoriented_normal finer bp normal (sub iw) (geom w (sub iw)).1 (geom w (sub iw)).2 (ε/2) (half_pos ep)
    filter_upwards [angle,Metric.tendsto_nhds.mp spatial h hp,Metric.tendsto_nhds.mp (cv.tendsto.comp param) (ε/2) (half_pos ep)] with i row near vary
    have a:=min_lt_iff.mp (row (p i).1 near)
    change dist (V (p i).2) (V w)<ε/2 at vary
    change min ‖N (p i).1-V (p i).2‖ ‖N (p i).1+V (p i).2‖<ε
    rcases a with a|a
    · refine min_lt_iff.mpr (Or.inl ?_);have tri:=dist_triangle (N (p i).1) (V w) (V (p i).2)
      rw [dist_comm (V w),dist_eq_norm (N (p i).1) (V (p i).2),dist_eq_norm (N (p i).1) (V w)] at tri
      linarith only [tri,a,vary]
    · refine min_lt_iff.mpr (Or.inr ?_);have tri:=norm_add_le (N (p i).1+V w) (V (p i).2-V w)
      rw [show N (p i).1+V w+(V (p i).2-V w)=N (p i).1+V (p i).2 by abel,←dist_eq_norm] at tri
      linarith only [tri,a,vary]
  obtain ⟨d,dp,rows⟩:=uniform_neighborhood_of_converging_seeds l finer T P compact seq
  refine ⟨d,dp,rows.mono ?_⟩
  intro i row w iw p near
  apply row (J w) ⟨w,iw,rfl⟩ (p,w)
  change dist (Z i p,w) (X w,w)<d
  rw [Prod.dist_eq,dist_self,max_lt_iff]
  exact ⟨near,dp⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.centered_original_dilation_has_a_genuine_smooth_immersed_chart_with_the_original_material_normal
#print axioms TwoAxisHelicoid.Paper.RegularCenteredMaterialTrack.original_tangent_planes_approach_the_parameter_tangent_planes_uniformly_on_every_compact_parameter_set
