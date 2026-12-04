import TwoAxisHelicoid.PaperIntrinsicHeightObservables

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric Bundle Manifold
open scoped Topology ContDiff Manifold ENNReal
open DifferentialGeometry
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-- All intrinsic height-metric balls of fixed radius meeting a fixed
physical compact set are trapped uniformly in another compact subset of
the same positive halfspace, independently of the manifold or immersion. -/
theorem exists_compact_trapping_height_metric_balls (T:E3→L[ℝ]ℝ) (unit:‖T‖≤1)
    {C:Set E3} (compact:IsCompact C) (non:C.Nonempty) (inside:C⊆{y:E3 | 0<T y}) (R:ℝ) :
    ∃ K:Set E3,IsCompact K ∧ K⊆{y:E3|0<T y} ∧
      ∀ {M:Type} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M] [PreconnectedSpace M]
        (g:SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (X:M→E3),
        ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) 1 X → (∀ p,0<T (X p)) →
        (∀ (p:M) (v:TangentSpace 𝓘(ℝ,ℂ) p),Real.sqrt (g.inner p v v)=‖mvfderiv 𝓘(ℝ,ℂ) X p v‖/T (X p)) →
        ∀ p:M,X p∈C → ∀ x:M,riemannianEDistOf g p x≤ENNReal.ofReal R → 0≤R → X x∈K := by
  have nz (x:E3) (hx:x∈C) : x≠0:=by intro eq;subst x;simpa using inside hx
  have lh:ContinuousOn (fun y:E3=>Real.log (T y)) C:=T.continuous.continuousOn.log fun x hx=>(inside hx).ne'
  have lr:ContinuousOn (fun y:E3=>Real.log ‖y‖) C:=continuous_norm.continuousOn.log fun x hx=>norm_ne_zero_iff.mpr (nz x hx)
  obtain ⟨a,_,least⟩:=compact.exists_isMinOn non lh
  obtain ⟨b,_,most⟩:=compact.exists_isMaxOn non lr
  let A:=Real.exp (Real.log (T a)-R)
  let B:=Real.exp (Real.log ‖b‖+R)
  let K:=closedBall (0:E3) B ∩ {y:E3|A≤T y}
  refine ⟨K,(isCompact_closedBall _ _).inter_right (isClosed_le continuous_const T.continuous),
    fun y hy=>(Real.exp_pos _).trans_le hy.2,?_⟩
  intro M _ _ _ _ _ g X sx pos speed p pin x close rp
  let _:=intrinsicSurfaceMetric g
  obtain ⟨h,n⟩ := intrinsic_height_coordinates_lipschitz g sx T unit pos speed
  have dp:dist p x≤R:=by
    have de:edist p x≤ENNReal.ofReal R:=by simpa only [intrinsicSurfaceMetric_edist] using close
    rw [edist_dist] at de
    exact (ENNReal.ofReal_le_ofReal_iff rp).mp de
  have sh: |Real.log (T (X p))-Real.log (T (X x))|≤R:=by
    simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using (h.dist_le_mul p x).trans (by simpa only [NNReal.coe_one,one_mul] using dp)
  have sn: |Real.log ‖X p‖-Real.log ‖X x‖|≤R:=by
    simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using (n.dist_le_mul p x).trans (by simpa only [NNReal.coe_one,one_mul] using dp)
  have xnz:X x≠0:=by intro eq;have hp:=pos x;rw [eq,map_zero] at hp;exact (lt_irrefl _ hp)
  refine ⟨?_,?_⟩
  · change dist (X x) 0≤Real.exp (Real.log ‖b‖+R)
    rw [dist_zero_right,←Real.exp_log (norm_pos_iff.mpr xnz),Real.exp_le_exp]
    have up:Real.log ‖X p‖≤Real.log ‖b‖:=most pin
    linarith only [up,(abs_le.mp sn).1]
  · change Real.exp (Real.log (T a)-R)≤T (X x)
    rw [←Real.exp_log (pos x),Real.exp_le_exp]
    have lo:Real.log (T a)≤Real.log (T (X p)):=least pin
    linarith only [lo,(abs_le.mp sh).2]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.exists_compact_trapping_height_metric_balls
