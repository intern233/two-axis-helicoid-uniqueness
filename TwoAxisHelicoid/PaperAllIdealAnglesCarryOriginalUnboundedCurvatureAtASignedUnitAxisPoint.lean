import TwoAxisHelicoid.PaperARealMarkedSingularityCanBeNormalizedAtArbitrarilySmallPhysicalScales
import TwoAxisHelicoid.PaperEveryIdealSectorAwayFromTheRaysForcesANonzeroMarkedAxialSingularity
import TwoAxisHelicoid.PaperEveryRoundIdealNeighborhoodContainsAnOpenWindowAvoidingTwoMarks

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- At arbitrarily small original scales there are simultaneously a sample
with large rescaled curvature and a nearby sample with the given ideal
mark. They converge to the same physical point and need not coincide. -/
def OriginalMarkedCurvatureConcentration (s:PaperSurface)(D:s.carrier→ℂ)(z:E3)(w:ℂ):Prop:=
  ∀V∈𝓝 z,∀W∈𝓝 w,∀ε:ℝ,0<ε → ∀K:ℝ,∃a:ℝ,0<a ∧ a<ε ∧ ∃p q:s.carrier,
    a • coordinateToEuclidean (s.position p)∈V ∧ K<surfaceCurvatureScale (fun x=>a • s.position x) p ∧
    a • coordinateToEuclidean (s.position q)∈V ∧ D q∈W

theorem original_marked_curvature_concentration_closed_in_the_ideal_label
    (s:PaperSurface)(D:s.carrier→ℂ)(z:E3):IsClosed {w:ℂ|OriginalMarkedCurvatureConcentration s D z w}:=by
  rw [← closure_subset_iff_isClosed]
  intro w hw V near W window ε ep K
  obtain ⟨u,inside,good⟩:=mem_closure_iff.mp hw (interior W) isOpen_interior (mem_interior_iff_mem_nhds.mpr window)
  exact good V near W (mem_interior_iff_mem_nhds.mp inside) ε ep K

/-- Every individual ideal angle, including the marked ends and the
interfaces of the two open sign arcs, occurs at one of the two unit
axial poles with arbitrarily large true rescaled curvature nearby.
The strict ideal sign, where present, determines which pole occurs. -/
theorem no_fill_each_ideal_point_has_genuine_curvature_concentration_at_a_matching_unit_pole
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
    ∀w:RoundEndIdealCircle r,
      (0≤g w ∧ OriginalMarkedCurvatureConcentration s (d ∘ j) m w) ∨
      (g w≤0 ∧ OriginalMarkedCurvatureConcentration s (d ∘ j) (-m) w):=by
  let _:=S
  obtain ⟨m,g,u,v,axis,gc,gu,gv,sectors⟩:=no_fill_every_ideal_sector_away_from_ray_ends_produces_nonzero_axial_curvature_concentration
    s hs normal hS no horizontal vertical j jp d rp rr atlas core target rad cofinal
  let P:Set (RoundEndIdealCircle r):={w|0≤g w ∧ OriginalMarkedCurvatureConcentration s (d ∘ j) m w}
  let Q:Set (RoundEndIdealCircle r):={w|g w≤0 ∧ OriginalMarkedCurvatureConcentration s (d ∘ j) (-m) w}
  have pre(z:E3):IsClosed {w:RoundEndIdealCircle r|OriginalMarkedCurvatureConcentration s (d ∘ j) z w}:=
    (original_marked_curvature_concentration_closed_in_the_ideal_label s (d ∘ j) z).preimage continuous_subtype_val
  have cl:IsClosed (P∪Q):=((isClosed_le continuous_const gc).inter (pre m)).union ((isClosed_le gc continuous_const).inter (pre (-m)))
  refine ⟨m,g,u,v,axis,gc,gu,gv,?_⟩
  intro w
  change w∈P∪Q
  by_contra miss
  obtain ⟨W,o,ne,sub,nu,nv⟩:=actual_round_ideal_window_avoids_any_two_ray_ends rp u v cl.isOpen_compl ⟨w,miss⟩
  obtain ⟨z,zw,y,b,_,_,_,_,_,a,T,L,l,A,sh,finer,_,blow,_,_,_,_,_,t,tn,ts,mark,_,sign⟩:=sectors W o ne nu nv
  apply sub zw
  have atPole(c:ℝ)(cp:0<c):OriginalMarkedCurvatureConcentration s (d ∘ j) (c • (t • m)) z:=by
    intro V near W window ε ep K
    exact raw_marked_singularity_gives_joint_original_concentration_after_any_dilation s (d ∘ j) A.positive sh finer mark (blow _ ts) cp near window ep K
  rcases lt_or_gt_of_ne tn with neg|pos
  · right
    have cv:=atPole (-t)⁻¹ (inv_pos.mpr (neg_pos.mpr neg))
    rw [smul_smul,show (-t)⁻¹*t= -1 by field_simp,neg_one_smul] at cv
    exact ⟨nonpos_of_mul_nonneg_right sign neg,cv⟩
  · left
    have cv:=atPole t⁻¹ (inv_pos.mpr pos)
    rw [smul_smul,inv_mul_cancel₀ tn,one_smul] at cv
    exact ⟨nonneg_of_mul_nonneg_right sign pos,cv⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.original_marked_curvature_concentration_closed_in_the_ideal_label
#print axioms TwoAxisHelicoid.Paper.no_fill_each_ideal_point_has_genuine_curvature_concentration_at_a_matching_unit_pole
