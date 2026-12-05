import TwoAxisHelicoid.PaperTheCompactSphereBoundedMinimalDiskWeakChordArcEstimateAloneExcludesTheBoundedNonflatLeafAlternativeWithoutAnyConformalEndOrMarkedAxisAssumption
import TwoAxisHelicoid.PaperOneLocalWeakChordArcWindowAlongAnyCofinalSubfamilyAtEachNonzeroFlatFacePointAlreadyExcludesBoundedNonflatLeavesOfAnUnmarkedOriginalBlowdown
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace NNReal

/-- Center the transverse sphere cut on the first actual endpoint. Its
weak chord-arc path stays inside a fixed off-origin physical ball, with
uniform speed for every sufficiently late sample. -/
theorem weak_chord_arc_on_centered_compact_original_disks_gives_a_bounded_component_path_window_at_every_nonzero_spatial_location_of_any_original_scaling_sequence
    (s:PaperSurface)(ca:WeakChordArcOnCenteredCompactOriginalDisks s)
    {a:ℕ→ℝ}(ap:∀i,0<a i)(sh:Tendsto a atTop (𝓝 0)){l:Filter ℕ}[NeBot l](finer:l≤atTop)
    {x:E3}(nz:x≠0):HasOneLocalBoundedComponentPathWindow (fun i (p:s.carrier)=>a i • coordinateToEuclidean (s.position p)) l x:=by
  let X:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (s.position p)
  obtain ⟨δ,dp,short⟩:=ca
  obtain ⟨B,_,cut⟩:=paper_dilated_transverse_ball_disks s
  let ρ:=‖x‖/32
  have xp:=norm_pos_iff.mpr nz
  have rp:0<ρ:=div_pos xp (by norm_num)
  have size:32*ρ=‖x‖:=by dsimp [ρ];ring
  let b:=min ρ (δ*ρ)
  have bp:0<b:=lt_min rp (mul_pos dp rp)
  have br:b≤ρ:=min_le_left _ _
  have bd:b≤δ*ρ:=min_le_right _ _
  refine ⟨b,bp,8*ρ,by positivity,by linarith only [rp,size],b,bp,3*ρ,?_⟩
  have shrink:∀ᶠ i in l,a i*B<ρ:=(show Tendsto (fun i=>a i*B) l (𝓝 0) by simpa only [zero_mul] using (sh.mono_left finer).mul_const B).eventually_lt_const rp
  apply Eventually.frequently
  filter_upwards [shrink] with i small
  intro p q nearP _ joined
  have near:dist (X i p) x<b:=mem_ball.mp nearP
  have tri:=dist_triangle x (X i p) 0
  rw [dist_zero_right,dist_zero_right,dist_comm x] at tri
  have req:a i*B+5*ρ≤‖X i p‖:=by linarith only [tri,near,br,size,rp,small]
  obtain ⟨r,rr,disk⟩:=cut (a i) (ap i) ρ rp (X i p) req
  have eq:coordinateToEuclidean ∘ (fun w:s.carrier=>a i • s.position w)=X i:=funext (fun w=>map_smul _ _ _)
  have realCut:TransverseDiskCutAt (fun w=>a i • s.position w) (X i p) r:=by
    unfold TransverseDiskCutAt
    rw [eq]
    exact disk
  obtain ⟨path,stay⟩:=joined
  have subset:range path⊆(X i) ⁻¹' ball (X i p) (δ*r):=by
    rintro _ ⟨t,rfl⟩
    have near':dist (X i (path t)) x<b:=mem_ball.mp (stay t)
    apply mem_ball.mpr
    have rad:=mul_lt_mul_of_pos_left rr.1 dp
    nlinarith only [dist_triangle_right (X i (path t)) (X i p) x,near',near,bd,rad,mul_pos dp rp]
  have hit:=(isPreconnected_range path.continuous).subset_connectedComponentIn path.source_mem_range subset path.target_mem_range
  obtain ⟨γ,k,lk,lip⟩:=short (a i) (ap i) p r (by linarith only [rr.1,rp]) realCut q hit
  refine ⟨γ,k,lip,by linarith only [rr.2,lk,rp],?_⟩
  intro t
  have time:dist t (0:unitInterval)≤1:=by change dist (t:ℝ) 0≤1;rw [Real.dist_eq,sub_zero,abs_of_nonneg t.property.1];exact t.property.2
  have dist:dist (X i (γ t)) (X i p)≤r/2:=by
    have variation:dist ((X i ∘ γ) t) ((X i ∘ γ) 0)≤(k:ℝ)*dist t 0:=lip.dist_le_mul t 0
    simpa only [comp_apply,Path.source] using variation.trans ((mul_le_mul_of_nonneg_left time k.coe_nonneg).trans (by simpa only [mul_one] using lk))
  exact mem_ball.mpr ((dist_triangle _ (X i p) _).trans_lt (by linarith only [dist,near,br,rr.2,rp]))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.weak_chord_arc_on_centered_compact_original_disks_gives_a_bounded_component_path_window_at_every_nonzero_spatial_location_of_any_original_scaling_sequence
