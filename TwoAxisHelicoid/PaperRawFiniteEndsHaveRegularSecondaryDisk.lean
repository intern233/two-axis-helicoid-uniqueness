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
equatorial point, with arbitrarily many original sheets over a full equatorial disk. -/
theorem raw_finite_conjugate_end_has_regular_secondary_equatorial_disk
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
                  (∃δ>0,∃C:ℝ,∀ᶠ i in atTop,∀p:s.carrier,dist (β i • coordinateToEuclidean (s.position p)) e<δ→
                    surfaceCurvatureScale (fun t=>β i • s.position t) p≤C) ∧
                  ∀w:E3,inner ℝ w n=0→dist w e<1/4→∀ε>0,∀m:ℕ,∀ᶠ i in atTop,
                    ∃T:Finset ℝ,T.card=m ∧ ∀u∈T,|u|<ε ∧ w+u • n∈range (fun p=>β i • coordinateToEuclidean (s.position p))) := by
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
  let Good:=fun (i:ℕ) (z:E3) (j:ℕ)=>‖z‖/2<‖centralHeightPlaneBase n z‖→0<‖z‖→
      Nonempty (PhysicalPlanarDiskFamily (fun t=>(a j/‖z‖) • coordinateToEuclidean (s.position t))
        (‖z‖⁻¹ • centralHeightPlaneBase n z) un (1/4) ‖z‖⁻¹ (i+2))
  obtain ⟨nc,uN,orth⟩:=original_geometric_normal_in_physical_chart s hs normal
  have ev(i:ℕ)(z:E3):∀ᶠ j in (l:Filter ℕ),Good i z j:=
    A.secondary_material_disks_for_equatorial_position nc uN orth finer iso regular hits outside un planes mult i z
  obtain ⟨t,k,ki,q,row,endpoint,high,_,bp,small,paired,_,tilt⟩:=ends b bc miss Good ev
  let Z:=fun i:ℕ=>(t i).val.val.position
  have pos(i:ℕ):0<‖Z i‖:=by have h:(i:ℝ)+1<‖Z i‖:=(row i).2.1;linarith only [h,Nat.cast_nonneg (α:=ℝ) i]
  have lev(i:ℕ):inner ℝ (Z i) n=c:=(t i).val.property
  obtain ⟨e,unit,eq,φ,fi,cv,curv,hits'⟩:=secondary_flat_disk_events_give_regular_equatorial_marks s un high pos lev bp small paired (fun i=>(row i).1)
  exact ⟨t ∘ φ,k ∘ φ,ki.comp fi,q ∘ φ,e,unit,eq,fun i=>⟨(row (φ i)).2.2,bp (φ i)⟩,
    endpoint.comp fi.tendsto_atTop,high.comp fi.tendsto_atTop,small.comp fi.tendsto_atTop,cv,tilt.comp fi.tendsto_atTop,curv,hits'⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_finite_conjugate_end_has_regular_secondary_equatorial_disk
