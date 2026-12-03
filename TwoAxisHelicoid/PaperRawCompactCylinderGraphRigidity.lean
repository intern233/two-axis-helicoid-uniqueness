import TwoAxisHelicoid.PaperRawCompactTranslateBoundary
import TwoAxisHelicoid.PaperRawPlaneRadiusMaximum
namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter Metric Topology
open scoped Topology
noncomputable section

/-- A compact part of the true minimal surface with a one-sheeted
boundary on a vertical cylinder is single-sheeted everywhere over
its planar projection. No orientability or topology of that part is
required. -/
theorem raw_compact_circle_graph_projection_injective {M:Set E3} [PreconnectedSpace M]
    (hM:IsEmbeddedMinimalPuncturedTorus M) {N:E3→E3} (normal:IsGeometricUnitNormalField M N)
    {K:Set M} (compact:IsCompact K) (outside:∃ x:M,x∉K) (r:ℝ)
    (circle:∀ q∈frontier K,‖spatialGraphProjection 0 2 (WithLp.ofLp (q:E3))‖=r)
    (boundary:InjOn (fun q:M => spatialGraphProjection 0 2 (WithLp.ofLp (q:E3))) (frontier K)) :
    InjOn (fun q:M => spatialGraphProjection 0 2 (WithLp.ofLp (q:E3))) K := by
  let P:=fun q:M => spatialGraphProjection 0 2 (WithLp.ofLp (q:E3))
  let h:=fun q:M => (q:E3) 1
  have c: Continuous P := (spatialGraphProjection 0 2).continuous.comp
    (surfaceCartesianEquiv.continuous.comp continuous_subtype_val)
  have noMax (q:M) : ¬IsLocalMax (fun x => ‖P x‖) q := raw_plane_radius_no_local_max hM normal q
  have bound (p:M) (pk:p∈K) : ‖P p‖≤r := by
    obtain ⟨q,qk,maximal⟩:=compact.exists_isMaxOn ⟨p,pk⟩ c.norm.continuousOn
    have edge : q∈frontier K := by
      refine ⟨subset_closure qk,?_⟩
      intro qi
      exact noMax q (Filter.mem_of_superset (mem_interior_iff_mem_nhds.mp qi) (fun _ hk => maximal hk))
    exact (maximal pk).trans_eq (circle q edge)
  have edge_of_eq (p:M) (pk:p∈K) (eq:‖P p‖=r) : p∈frontier K := by
    refine ⟨subset_closure pk,?_⟩
    intro pi
    apply noMax p
    filter_upwards [mem_interior_iff_mem_nhds.mp pi] with q qk
    exact (bound q qk).trans_eq eq.symm
  let v:=(![0,1,0]:Fin 3→ℝ)
  have dis:=raw_compact_translate_has_boundary_contact hM normal compact outside
    (v:=v) (i:=1) (by rfl) (by
      intro p pk q qk t tp meet
      have same : P p=P q := by
        apply Complex.ext
        · have eq:=congrFun meet 0
          change (p:E3) 0+t*0=(q:E3) 0 at eq
          change (p:E3) 0=(q:E3) 0
          simpa only [mul_zero,add_zero] using eq
        · have eq:=congrFun meet 2
          change (p:E3) 2+t*0=(q:E3) 2 at eq
          change (p:E3) 2=(q:E3) 2
          simpa only [mul_zero,add_zero] using eq
      have neq : p≠q := by
        rintro rfl
        have eq:=congrFun meet 1
        change (p:E3) 1+t*1=(p:E3) 1 at eq
        linarith
      have one (rad:‖P p‖=r) : False := by
        have a:=edge_of_eq p pk rad
        have b:=edge_of_eq q qk ((congrArg norm same).symm.trans rad)
        exact neq (boundary a b same)
      constructor
      · by_contra missing
        exact one (circle p ⟨subset_closure pk,missing⟩)
      · by_contra missing
        exact one ((congrArg norm same).trans (circle q ⟨subset_closure qk,missing⟩)))
  have coincide (p q:M) (same:P p=P q) :
      WithLp.ofLp (p:E3)+(h q-h p) • v=WithLp.ofLp (q:E3) := by
    funext i
    fin_cases i
    · change (p:E3) 0+_*0=(q:E3) 0
      rw [mul_zero,add_zero]
      exact congrArg Complex.re same
    · change h p+(h q-h p)*1=h q
      ring
    · change (p:E3) 2+_*0=(q:E3) 2
      rw [mul_zero,add_zero]
      exact congrArg Complex.im same
  intro p pk q qk same
  have level : h p=h q := by
    rcases lt_trichotomy (h p) (h q) with lo|eq|hi
    · exact (dis p pk q qk _ (sub_pos.mpr lo) (coincide p q same)).elim
    · exact eq
    · exact (dis q qk p pk _ (sub_pos.mpr hi) (coincide q p same.symm)).elim
  have eq:=coincide p q same
  rw [level,sub_self,zero_smul,add_zero] at eq
  exact Subtype.ext (congrArg coordinateToEuclidean eq)
end
end TwoAxisHelicoid.Paper
