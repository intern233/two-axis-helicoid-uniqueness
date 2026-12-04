import TwoAxisHelicoid.PaperRestartingPhysicalExponentialSteps
import TwoAxisHelicoid.IntrinsicSurfaceMetric
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace TwoAxisHelicoid.Paper
open Set Function Filter Complex Topology Metric Manifold Bundle
open scoped Topology ContDiff Manifold RealInnerProductSpace ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Geodesic DifferentialGeometry.Geometry.Riemannian.Exponential
  DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

variable {M:Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
  [T2Space M] [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)] [PreconnectedSpace M] [SigmaCompactSpace M]

/-- On a physical annulus of an actual minimal surface, if ordinary small
balls are compact, curvature controls the accumulated error from a fixed
straight tangent segment. The produced point is in the original manifold;
its intrinsic distance is bounded by the length of that segment. -/
theorem actual_minimal_surface_tracks_straight_segment_in_annulus
    (g:SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (Y:M→Fin 3→ℝ)
    (smooth:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3→ℝ) ∞ Y)
    (isometric:∀ p v w,inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p v)
      (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p w)=g.inner p v w)
    (regular:∀ q,RegularImmersionChart Y (chartAt ℂ q))
    (minimal:∀ q,coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    (p:M) (b:SurfaceEuclideanSpace) (z:ℂ) (N:ℕ) {C r R:ℝ} (cp:0≤C) (nz:0<‖z‖) :
    let P:=coordinateToEuclidean ∘ Y
    let F:=physicalTangentFrame g P isometric
    let h:=‖z‖
    let B:=C*h^2
    let E:=(N:ℝ)^2*B
    (∀ q y,edist (P q) (P y)≤riemannianEDistOf g q y) →
    (∀ q,riemannianEDistOf g p q≤ENNReal.ofReal (((N:ℝ)+1)*h) → r≤dist (P q) b → dist (P q) b≤R →
       IsCompact {y|riemannianEDistOf g q y≤ENNReal.ofReal (2*h)}) →
    (∀ q,riemannianEDistOf g p q≤ENNReal.ofReal (((N:ℝ)+1)*h) → r≤dist (P q) b → dist (P q) b≤R → surfaceCurvatureScale Y q≤C) →
    (∀ j:ℕ,j<N → r+h+E≤dist (P p+(j:ℝ) • F p z) b ∧ dist (P p+(j:ℝ) • F p z) b+h+E≤R) →
    ∃ (q:M) (v:ℂ),‖v‖=h ∧ riemannianEDistOf g p q≤ENNReal.ofReal ((N:ℝ)*h) ∧
       ‖F q v-F p z‖≤(N:ℝ)*B ∧ ‖P q-(P p+(N:ℝ) • F p z)‖≤E := by
  let _:NeZero (Module.finrank ℝ ℂ):=⟨ne_of_gt Module.finrank_pos⟩
  let _:=intrinsicSurfaceMetric g
  intro P F h B E lip compact curvature margin
  have hp:0<h:=nz
  have bp:0≤B:=mul_nonneg cp (sq_nonneg _)
  have meters (q y:M) (l:ℝ) (ln:0≤l):riemannianEDistOf g q y≤ENNReal.ofReal l ↔ dist q y≤l:=by
    rw [←intrinsicSurfaceMetric_edist,edist_dist,ENNReal.ofReal_le_ofReal_iff ln]
  obtain ⟨q,v,vh,dq,dv,dx⟩:=track_straight_ray_by_tangent_steps P (fun q w=>F q w) p z (h:=h) rfl bp N (by
    intro j jn q dq dx w wh
    let line:=P p+(j:ℝ) • F p z
    have err:(j:ℝ)^2*B≤E:=mul_le_mul_of_nonneg_right (by exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr jn.le) 2) bp
    have near:dist (P q) line≤E:=by rw [dist_eq_norm];exact dx.trans err
    have dis:dist line (P q)≤E:=by rwa [dist_comm]
    obtain ⟨ml,mr⟩:=margin j jn
    change r+h+E≤dist line b at ml
    change dist line b+h+E≤R at mr
    have low:r+h≤dist (P q) b:=by linarith [dist_triangle line (P q) b]
    have high:dist (P q) b+h≤R:=by linarith [dist_triangle (P q) line b]
    have jN:(j:ℝ)≤N:=Nat.cast_le.mpr jn.le
    have budget:0≤((N:ℝ)+1)*h:=by positivity
    have qcost:=dq.trans (mul_le_mul_of_nonneg_right (by linarith : (j:ℝ)≤(N:ℝ)+1) hp.le)
    have cmp:=compact q ((meters p q _ budget).2 qcost) (by linarith) (by linarith)
    obtain ⟨y,v,vh,dy,dv,dp⟩:=actual_geodesic_step_between_physical_frames g Y smooth isometric regular minimal q cmp w
      (by rw [wh];linarith) (C:=C) (by
        intro y dy
        rw [wh] at dy
        have sub:dist (P q) (P y)≤h:=by
          have e:=(lip q y).trans dy
          rwa [edist_dist,ENNReal.ofReal_le_ofReal_iff hp.le] at e
        apply curvature
        · apply (meters p y _ budget).2
          have hdy:dist q y≤h:=(meters q y h hp.le).1 dy
          nlinarith only [dist_triangle p q y,dq,hdy,mul_le_mul_of_nonneg_right jN hp.le]
        · linarith [dist_triangle (P q) (P y) b]
        · linarith [dist_triangle_left (P y) b (P q),dist_comm (P y) (P q)]
      )
    rw [wh] at vh dy dv dp
    exact ⟨y,v,vh,(meters q y h hp.le).mp dy,dv,dp⟩)
  exact ⟨q,v,vh,(meters p q _ (mul_nonneg (Nat.cast_nonneg _) hp.le)).2 dq,dv,dx⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.actual_minimal_surface_tracks_straight_segment_in_annulus
