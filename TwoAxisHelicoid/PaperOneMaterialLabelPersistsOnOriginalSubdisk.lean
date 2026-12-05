import TwoAxisHelicoid.PaperEscapingMaterialLimitFiber
import TwoAxisHelicoid.PaperRealRadialSubpathsOnOriginalLimitPlaques
import TwoAxisHelicoid.TwoAxisSingularSmoothLeaf
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function
open scoped Topology
/-- Spatial centers admitting a given simultaneous label limit form a
closed set; both variables come from the same original material samples. -/
theorem material_limit_centers_at_a_fixed_label_closed {E Q G:Type*}
    [PseudoMetricSpace E][PseudoMetricSpace G][Nonempty Q](l:Ultrafilter ℕ)(fine:(l:Filter ℕ)≤atTop)
    (Z:ℕ→Q→E)(D:Q→G)(u:G):IsClosed {x:E|u∈materialLimitFiber l Z D x}:=by
  apply isOpen_compl_iff.mp
  apply Metric.isOpen_iff.mpr
  intro x miss
  let Y:=fun i q=>(Z i q,D q)
  obtain ⟨r,rp,avoid⟩:=uniform_neighborhood_of_converging_seeds l fine Y (fun _ _=>False) (isCompact_singleton (x:=(x,u))) (by
    intro y hy q cv
    obtain rfl:y=(x,u):=hy
    obtain ⟨qx,qu⟩:=(Prod.tendsto_iff _ _).mp cv
    exact False.elim (miss ⟨q,qx,qu⟩))
  refine ⟨r,rp,?_⟩
  rintro v near ⟨q,qv,qu⟩
  have conv:Tendsto (fun i=>Y i (q i)) (l:Filter ℕ) (𝓝 (v,u)):=qv.prodMk_nhds qu
  have inB:(v,u)∈ball (x,u) r:=by
    change dist (v,u) (x,u)<r
    rw [Prod.dist_eq,dist_self,max_lt_iff];exact ⟨near,rp⟩
  obtain ⟨i,skip,hit⟩:=(avoid.and (conv.eventually (isOpen_ball.mem_nhds inB))).exists
  exact skip _ rfl (q i) hit

/-- A pointed limit chart carrying one actual material label at its center
carries that same label everywhere on a fixed open subdisk. -/
theorem actual_centered_patch_carries_one_material_ideal_label_on_subdisk
    {s:PaperSurface}{a:ℕ→ℝ}{l:Ultrafilter ℕ}{L:Set E3}{x:E3}
    (Q:ActualRegularLimitPatch s a l L x)(qc:∀i,ContinuousOn (Q.parameter i) (ball (0:ℂ) (1/4096)))
    {D:s.carrier→ℂ}{u:ℂ}(at0:Tendsto (fun i=>D (Q.parameter i 0)) (l:Filter ℕ) (𝓝 u))
    {r:ℝ}(rp:0<r)
    (control:∀ε>0,∀ᶠ i in (l:Filter ℕ),let Z:=fun p:s.carrier=>a i • coordinateToEuclidean (s.position p)
      ∀p:s.carrier,dist (Z p) x<r→∀q∈connectedComponentIn (Z ⁻¹' ball x (2*r)) p,dist (D q) (D p)<ε):
    ∃δ>0,δ<1/4096 ∧ ∀z∈ball (0:ℂ) δ,
      u∈materialLimitFiber l (fun i p=>a i • coordinateToEuclidean (s.position p)) D (coordinateToEuclidean (Q.position z)):=by
  obtain ⟨δ,_,dp,small,_,arc⟩:=Q.original_radial_subpaths_in_ball (show 0<2*r by positivity)
  refine ⟨δ,dp,small,?_⟩
  intro z hz
  let Z:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (s.position p)
  have conv(w:ℂ)(hw:w∈ball (0:ℂ) δ):Tendsto (fun i=>Z i (Q.parameter i w)) (l:Filter ℕ) (𝓝 (coordinateToEuclidean (Q.position w))):=by
    simpa only [Z,Function.comp_def,map_smul] using coordinateToEuclidean.continuous.continuousAt.tendsto.comp
      (Q.values.tendsto_at (ball_subset_ball small.le hw))
  have z0:(0:ℂ)∈ball (0:ℂ) δ:=mem_ball_self dp
  have center:Tendsto (fun i=>Z i (Q.parameter i 0)) (l:Filter ℕ) (𝓝 x):=by simpa only [Q.center] using conv _ z0
  refine ⟨fun i=>Q.parameter i z,conv z hz,Metric.tendsto_nhds.mpr ?_⟩
  intro ε ep
  filter_upwards [control (ε/2) (half_pos ep),arc,center.eventually (ball_mem_nhds x rp),
    (Metric.tendsto_nhds.mp at0) _ (half_pos ep)] with i hold paths start near
  let B:=ball (0:ℂ) δ
  let K:=Q.parameter i '' B
  have pre:IsPreconnected K:=(convex_ball (0:ℂ) δ).isPreconnected.image _ ((qc i).mono (ball_subset_ball small.le))
  have fits:K ⊆ (Z i) ⁻¹' ball x (2*r):=by
    rintro _ ⟨v,hv,rfl⟩
    change a i • coordinateToEuclidean (s.position (Q.parameter i v))∈ball x (2*r)
    simpa only [one_smul] using (paths v hv 1 ⟨zero_le_one,le_rfl⟩).1
  have same:=pre.subset_connectedComponentIn (show Q.parameter i 0∈K from ⟨0,z0,rfl⟩) fits (show Q.parameter i z∈K from ⟨z,hz,rfl⟩)
  have frac:=hold _ start _ same
  exact (dist_triangle (D (Q.parameter i z)) (D (Q.parameter i 0)) u).trans_lt (by linarith)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.material_limit_centers_at_a_fixed_label_closed
#print axioms TwoAxisHelicoid.Paper.actual_centered_patch_carries_one_material_ideal_label_on_subdisk
