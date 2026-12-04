import TwoAxisHelicoid.PaperSecondaryFullEquatorialConcentration
import TwoAxisHelicoid.PaperRegularSecondaryEquatorialMarks
import TwoAxisHelicoid.PaperRawPrescribedPlaneSecondaryMarks
import TwoAxisHelicoid.PaperCentralLimitPlaneDeterminesAllDoubleNormals
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Metric Matrix
open scoped Topology ContDiff Manifold RealInnerProductSpace
set_option maxHeartbeats 1000000

/-- A finite real endpoint of the actual conjugate coordinate on a nonhorizontal
leaf produces a second blow-down where the escaping marks converge to a regular
equatorial point, with curvature control and diverging physical area at every nonzero point of the entire equatorial plane. -/
theorem raw_finite_conjugate_end_has_entire_regular_secondary_plane
    (s:PaperSurface) {M:Set E3} (hs:s.image=M) {N:E3→E3} (normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S)
    (no:letI:=S
        ¬∃T:ChartedSpace ℂ (OnePoint M),letI:=T
            IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M))
    {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop) (shrinks:Tendsto a atTop (𝓝 0))
    {P L:Set E3} (A:BlowdownRegularAtlas s a l P L) (iso:P⊆{0})
    (regular:∀x∉P,∃V∈𝓝 x,∃B:ℝ,∀ᶠ j in atTop,∀p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V→
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ j in atTop,∃p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ j in atTop,∀p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V):
    ∃n:E3,‖n‖=1 ∧ ∀ x∈L \ P,
      let E := {w:E3 | inner ℝ w n = inner ℝ x n} \ P
      A.leaf x ≠ E →
      ∀ xr : x∈L \ P,
        letI := (A.removableLeafChartCore finer regular xr).toTopologicalSpace
        ∃ h : FilledLeafExactConormal (A.leaf x) P, ∃ B : Set ℝ, B.Countable ∧
          ∀ c∉B, ∀ p : (fun q : RemovableLeafPoint (A.leaf x) P => inner ℝ q.position n) ⁻¹' {c},
            let D := connectedComponent p
            let v := fun q : D => surfaceCartesianEquiv n ⬝ᵥ h.primitive q.val.val
            IsOpenEmbedding v ∧ Convex ℝ (range v) ∧
              (∃ e : ℝ ≃ₜ D, IsClosedEmbedding (fun t => (e t).val.val.position) ∧ IsProperMap (fun t => (e t).val.val.position)) ∧
              (∀ b∈closure (range v), b∉range v →
                ∃t:ℕ→D, ∃k:ℕ→ℕ, StrictMono k ∧ ∃q:ℕ→s.carrier,∃e:E3,
                  let Z:=fun i=>(t i).val.val.position
                  let X:=fun i=>coordinateToEuclidean (s.position (q i))
                  let β:=fun i=>a (k i)/‖Z i‖
                  ‖e‖=1 ∧ inner ℝ e n=0 ∧
                  (∀i,inner ℝ (a (k i) • X i) n=c ∧ 0<β i) ∧
                  Tendsto (fun i=>v (t i)) atTop (𝓝 b) ∧ Tendsto (fun i=>‖Z i‖) atTop atTop ∧
                  Tendsto β atTop (𝓝 0) ∧ Tendsto (fun i=>β i • X i) atTop (𝓝 e) ∧
                  Tendsto (fun i=>(1+‖a (k i) • X i‖)*‖coordinateToEuclidean
                    (surfaceCartesianEquiv (N (X i)) ⨯₃ surfaceCartesianEquiv n)‖) atTop (𝓝 0) ∧
                  originalScalesRegularConcentrationPlane s β n) := by
  obtain ⟨n,T,un,_,zt,_,fib,plane⟩:=raw_no_conformal_fill_forces_complete_parallel_concentration_planes s hs normal hS no finer shrinks A iso regular hits outside
  have planes(y:E3)(hy:inner ℝ y n=0)(out:y∉P):A.leaf y={z:E3|inner ℝ z n=0} \ P:=by
    simpa only [hy] using plane y (hy.symm ▸ zt) out
  have mult(y:E3)(hy:inner ℝ y n=0)(out:y∉P):A.HasUnboundedNormalFiber y:=(fib y out).mp (hy.symm ▸ zt)
  obtain ⟨m,_,others,central⟩:=raw_no_conformal_fill_forces_parallel_double_planes_at_isolated_origin s hs normal hS no finer shrinks A iso regular hits outside
  have double:=A.convert_parallel_double_plane_normal iso un planes others central
  have all:=raw_point_dependent_secondary_marks_for_prescribed_parallel_plane_normal s hs normal finer shrinks A iso regular hits outside n double
  refine ⟨n,un,?_⟩
  intro x hx E nonflat xr
  let _:=(A.removableLeafChartCore finer regular xr).toTopologicalSpace
  obtain ⟨h,B,count,lines⟩:=all x hx nonflat xr
  refine ⟨h,B,count,?_⟩
  intro c cb p D v
  obtain ⟨embedding,conv,line,ends⟩:=lines c cb p
  refine ⟨embedding,conv,line,?_⟩
  intro b bc miss
  obtain ⟨nc,uN,orth⟩:=original_geometric_normal_in_physical_chart s hs normal
  have base:=A.secondary_material_disks_for_equatorial_position nc uN orth finer iso regular hits outside un planes mult
  have ev:=equatorialSecondaryDiskEvent_eventually un base
  obtain ⟨t,k,ki,q,row,endpoint,high,_,bp,small,paired,_,tilt⟩:=ends b bc miss (equatorialSecondaryDiskEvent s a un) ev
  let Z:=fun i:ℕ=>(t i).val.val.position
  have pos(i:ℕ):0<‖Z i‖:=by have h:(i:ℝ)+1<‖Z i‖:=(row i).2.1;linarith only [h,Nat.cast_nonneg (α:=ℝ) i]
  have lev(i:ℕ):inner ℝ (Z i) n=c:=(t i).val.property
  have full:=selected_secondary_events_force_entire_regular_concentration_plane s un pos high bp small (fun i=>(row i).1)
  obtain ⟨_,e,unit,eq,φ,fi,limit,_⟩:=finite_height_has_equatorial_subsequence un high pos lev
  have cv:Tendsto (fun i=>(a (k (φ i))/‖Z (φ i)‖) • coordinateToEuclidean (s.position (q (φ i)))) atTop (𝓝 e):=by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have add:=(paired.comp fi.tendsto_atTop).add (tendsto_iff_dist_tendsto_zero.mp limit)
    rw [add_zero] at add
    exact squeeze_zero (fun _=>dist_nonneg) (fun i=>dist_triangle _ (‖Z (φ i)‖⁻¹ • Z (φ i)) e) add
  exact ⟨t ∘ φ,k ∘ φ,ki.comp fi,q ∘ φ,e,unit,eq,fun i=>⟨(row (φ i)).2.2,bp (φ i)⟩,
    endpoint.comp fi.tendsto_atTop,high.comp fi.tendsto_atTop,small.comp fi.tendsto_atTop,cv,tilt.comp fi.tendsto_atTop,full.subsequence fi⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_finite_conjugate_end_has_entire_regular_secondary_plane
