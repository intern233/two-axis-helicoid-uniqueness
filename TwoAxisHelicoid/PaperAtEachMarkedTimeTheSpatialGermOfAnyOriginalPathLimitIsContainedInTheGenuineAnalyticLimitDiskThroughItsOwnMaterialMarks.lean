import TwoAxisHelicoid.PaperAnyOriginalMaterialPathStayingOverAProjectedDiskAgreesWithTheUniqueContinuousSectionThroughItsSeedAcrossTheWholeSpecifiedTimeInterval
import TwoAxisHelicoid.PaperAUniformlyCoLipschitzProjectionOfOneGenuineNonflatCenteredDiskGivesTrueOriginalSectionsThroughItsOwnCentersSimultaneouslyConfinedToAnyOpenSetContainingItsCompactDisk
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology unitInterval
/-- If genuine original disk centers match a material path at a time
sample and the limit disk has a lower projected chord, then the
pointwise limit of the trajectories lies in that exact spatial disk
germ at the marked time. -/
theorem CenteredOriginalLimitDisk.the_germ_of_a_pointwise_limit_of_true_original_material_lifts_is_contained_in_the_exact_analytic_disk_germ_at_its_own_center
    {s:PaperSurface}{p:ℕ→s.carrier}{b:ℕ→ℝ}{l:Ultrafilter ℕ}(Q:CenteredOriginalLimitDisk s p b l)
    (bp:∀i,0<b i){n:E3}(un:‖n‖=1){d m:ℝ}(dp:0<d)(sm:d<Q.radius)(mp : 0 < m)
    (T:I→ℂ)(ct:Continuous T)(f:ℕ→I→s.carrier)(F:I→E3)(a:I):
    let Z:=fun i u=>coordinateToEuclidean (centeredCurvatureDilation s.position (p i) (b i) u)
    let X:=fun u=>coordinateToEuclidean (Q.position u)
    let P:=concentrationPlaneProjection un
    (∀u∈closedBall (0:ℂ) d,∀v∈closedBall (0:ℂ) d,m*dist u v≤dist (P (X u)) (P (X v))) →
    (∀ᶠ i in (l:Filter ℕ),Q.parameter i 0=f i a ∧ Continuous (f i) ∧ ∀u,P (Z i (f i u))=T u) →
    (∀u,Tendsto (fun i=>Z i (f i u)) (l:Filter ℕ) (𝓝 (F u))) →
    Filter.map F (𝓝 a) ≤ Filter.map X (𝓝 (0:ℂ)) := by
  let _:T2Space s.carrier:=s.closedEmbedding.isEmbedding.t2Space
  intro Z X P chords seeds limits V vnear
  change X ⁻¹' V∈𝓝 (0:ℂ) at vnear
  obtain ⟨s',sp,inside⟩:=Metric.mem_nhds_iff.mp vnear
  let r:=min s' d/2
  have rp:0<r:=half_pos (lt_min sp dp)
  have rs:r<s':=(half_lt_self (lt_min sp dp)).trans_le (min_le_left _ _)
  have rd:r≤d:=(half_le_self (lt_min sp dp).le).trans (min_le_right _ _)
  let A:=X '' closedBall (0:ℂ) r
  have sub:closedBall (0:ℂ) r⊆ball 0 Q.radius:=closedBall_subset_ball (rd.trans_lt sm)
  have C:ContinuousOn X (closedBall 0 r):=(coordinateToEuclidean.continuous.comp_continuousOn Q.analytic.continuousOn).mono sub
  have closed:IsClosed A:=((isCompact_closedBall (0:ℂ) r).image_of_continuousOn C).isClosed
  have AV:A⊆V:=by rintro _ ⟨u,hu,rfl⟩;exact inside (closedBall_subset_ball rs hu)
  have Rpos:0 < m/2*r:=mul_pos (half_pos mp) rp
  obtain ⟨η,ηp,close⟩:=Metric.mem_nhds_iff.mp (ct.continuousAt (ball_mem_nhds (T a) Rpos))
  change ∀ᶠ v in 𝓝 a,F v∈V
  filter_upwards [ball_mem_nhds a ηp] with v vclose
  apply AV
  by_contra miss
  obtain ⟨h,hp,away⟩:=Metric.isOpen_iff.mp closed.isOpen_compl (F v) miss
  let U:={y:E3|h/2<dist y (F v)}
  have op:IsOpen U:=isOpen_lt continuous_const (continuous_id.dist continuous_const)
  have fits(u:ℂ)(hu:u∈closedBall (0:ℂ) r):X u∈U:=by
    change h/2<dist (X u) (F v)
    by_contra! near
    exact away (mem_ball.mpr (near.trans_lt (half_lt_self hp))) (mem_image_of_mem _ hu)
  have charts:=Q.one_true_disk_with_a_lower_projected_chord_bound_supplies_original_sections_in_every_open_spatial_neighborhood_of_its_closed_subdisk bp un rp (rd.trans_lt sm) mp U op fits
    (fun u hu v hv=>chords u (closedBall_subset_closedBall rd hu) v (closedBall_subset_closedBall rd hv))
  have absurd:∀ᶠ i in (l:Filter ℕ),False:=by
    filter_upwards [charts,seeds,Metric.tendsto_nhds.mp (limits v) (h/2) (half_pos hp)] with i ⟨g,cg,center,law⟩ ⟨seed,cf,lift⟩ near
    have eq:P (Z i (Q.parameter i 0))=T a:=seed ▸ lift a
    change ContinuousOn g (ball (P (Z i (Q.parameter i 0))) (m/2*r)) at cg
    change g (P (Z i (Q.parameter i 0)))=Q.parameter i 0 at center
    change ∀z∈ball (P (Z i (Q.parameter i 0))) (m/2*r),_ at law
    rw [eq] at cg center law
    have all(w:I)(hw:w∈uIcc a v):T w∈ball (T a) (m/2*r):=by
      have dr:dist a w≤dist a v:=Real.dist_left_le_of_mem_uIcc (show w.val∈uIcc a.val v.val from hw)
      exact close (mem_ball.mpr ((dist_comm w a).trans_lt (dr.trans_lt ((dist_comm a v).trans_lt (mem_ball.mp vclose)))))
    have idv:=an_actual_section_on_an_open_projection_disk_determines_the_end_of_every_material_path_with_that_seed_and_projected_subinterval (P ∘ Z i) (f i) cf T ct lift _ isOpen_ball g cg
      (fun z hz=>(law z hz).1) a v all (center.trans seed)
    have outside:Z i (f i v)∈U:=idv ▸ (law _ (all v right_mem_uIcc)).2
    exact near.not_ge (show h/2≤dist (Z i (f i v)) (F v) from le_of_lt outside)
  exact absurd.exists.elim fun _ h=>h
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.CenteredOriginalLimitDisk.the_germ_of_a_pointwise_limit_of_true_original_material_lifts_is_contained_in_the_exact_analytic_disk_germ_at_its_own_center
