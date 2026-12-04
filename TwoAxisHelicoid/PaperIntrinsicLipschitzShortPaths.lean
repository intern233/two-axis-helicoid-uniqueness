import TwoAxisHelicoid.PaperFinitePathSpeedClock
import TwoAxisHelicoid.PaperLipschitzPathClock
import TwoAxisHelicoid.PaperIntrinsicRiemannianShortPaths

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Metric Topology Manifold Bundle MeasureTheory
open scoped Topology ContDiff Manifold ENNReal NNReal unitInterval
open DifferentialGeometry
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-- Incomplete smooth Riemannian manifolds still admit paths between two
points whose Lipschitz speed is smaller than any strict upper bound on
their intrinsic distance. This uses only a near-minimizing smooth arc. -/
theorem intrinsicSurfaceMetric_short_lipschitz_paths {M:Type*}
    [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M] [PreconnectedSpace M]
    (g:SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) :
    letI:=intrinsicSurfaceMetric g
    ∀ p q:M,∀ R:ℝ,dist p q<R → ∃ (γ:Path p q) (b:ℝ≥0),(b:ℝ)<R ∧ LipschitzWith b γ := by
  let _:=intrinsicSurfaceMetric g
  let _ : RiemannianBundle (TangentSpace 𝓘(ℝ,ℂ):M→Type _) := ⟨g.toRiemannianMetric⟩
  intro p q R close
  have near:Manifold.riemannianEDist 𝓘(ℝ,ℂ) p q<ENNReal.ofReal R:=by
    rw [←show riemannianEDistOf g p q=Manifold.riemannianEDist 𝓘(ℝ,ℂ) p q from rfl,
      ←intrinsicSurfaceMetric_edist,edist_dist]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg).mpr close
  obtain ⟨f,f0,f1,sm,short⟩:=Manifold.exists_lt_of_riemannianEDist_lt near
  let w:=fun t:ℝ=> ‖mfderiv 𝓘(ℝ) 𝓘(ℝ,ℂ) f t 1‖ₑ
  have length (a b:ℝ):Manifold.pathELength 𝓘(ℝ,ℂ) f a b=∫⁻ t in Icc a b,w t:=Manifold.pathELength_eq_lintegral_mfderiv_Icc
  have finite:Manifold.pathELength 𝓘(ℝ,ℂ) f 0 1≠⊤:=short.trans_le le_top |>.ne
  obtain ⟨τ,start,clock⟩:=finite_interval_speed_has_continuous_clock w ((length 0 1) ▸ finite)
  have ctl (s t:unitInterval) (st:s≤t):dist (f s) (f t)≤τ t-τ s:=by
    have le:=Manifold.riemannianEDist_le_pathELength
      (sm.mono (Icc_subset_Icc s.2.1 t.2.2)) (show f s=f s from rfl) (show f t=f t from rfl) st
    have lt:Manifold.pathELength 𝓘(ℝ,ℂ) f s t≠⊤:=
      ne_top_of_le_ne_top finite (Manifold.pathELength_mono s.2.1 t.2.2)
    rw [clock s t st,←length]
    have eq:edist (f s) (f t)=Manifold.riemannianEDist 𝓘(ℝ,ℂ) (f s) (f t):=intrinsicSurfaceMetric_edist _ _ _
    have h := ENNReal.toReal_mono lt (show edist (f s) (f t)≤Manifold.pathELength 𝓘(ℝ,ℂ) f s t from eq ▸ le)
    rwa [edist_dist,ENNReal.toReal_ofReal dist_nonneg] at h
  have endpos:0≤τ 1:=by have :=ctl 0 1 zero_le_one;rw [start,sub_zero] at this;exact dist_nonneg.trans this
  have endlt:τ 1<R:=by
    have same:=clock 0 1 zero_le_one
    rw [start,sub_zero] at same
    rw [same,←length]
    exact (ENNReal.toReal_lt_toReal finite ENNReal.ofReal_ne_top).mpr short |>.trans_eq (ENNReal.toReal_ofReal (dist_nonneg.trans close.le))
  have bd(s t:unitInterval):dist (f s) (f t)≤|τ s-τ t|:=by
    rcases le_total s t with h|h
    · exact (ctl s t h).trans ((le_abs_self _).trans_eq (abs_sub_comm _ _))
    · rw [dist_comm];exact (ctl t s h).trans (le_abs_self _)
  obtain ⟨F,lip,first,last,_⟩:=lipschitz_path_of_continuous_clock (fun t=>f t) τ start endpos bd
  exact ⟨⟨⟨F,lip.continuous⟩,first.trans f0,last.trans f1⟩,⟨τ 1,endpos⟩,endlt,lip⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.intrinsicSurfaceMetric_short_lipschitz_paths
