import TwoAxisHelicoid.PaperActualAnnularTangentTracking
import TwoAxisHelicoid.PaperTiltedDirectionAnnularMargins
import TwoAxisHelicoid.PaperPhysicalPositionIntrinsicBound
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace TwoAxisHelicoid.Paper
open Set Function Filter Complex Topology Metric Manifold Bundle
open scoped Topology ContDiff Manifold RealInnerProductSpace ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Geodesic DifferentialGeometry.Geometry.Riemannian.Exponential
  DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

universe u

/-- On an annulus with small curvature times physical radius and compact
intrinsic quarter-radius balls, a definite tangent tilt produces a true point
strictly across the plane. Both its height and the intrinsic cost are measured
at the initial physical radius. All constants are uniform in the surface. -/
theorem small_weighted_curvature_tilt_forces_physical_plane_crossing {η:ℝ} (ep:0<η) :
    ∃ a K L:ℝ,0<a ∧ 0<K ∧ 0<L ∧
    ∀ {M:Type u} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
      [T2Space M] [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)] [PreconnectedSpace M] [SigmaCompactSpace M]
    (g:SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (Y:M→Fin 3→ℝ)
    (_smooth:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3→ℝ) ∞ Y)
    (isometric:∀ p v w,inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p v)
      (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p w)=g.inner p v w)
    (_regular:∀ q,RegularImmersionChart Y (chartAt ℂ q))
    (_minimal:∀ q,coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    (p:M) (b:SurfaceEuclideanSpace) (f:SurfaceEuclideanSpace→L[ℝ]ℝ),‖f‖≤1 →
    let P:=coordinateToEuclidean ∘ Y
    let F:=physicalTangentFrame g P isometric
    let r:=dist (P p) b
    0<r → (∃ u:ℂ,‖u‖=1 ∧ f (F p u)≤ -η) →
    (∀ q,riemannianEDistOf g p q≤ENNReal.ofReal ((2*L)*r) → a*r≤dist (P q) b → dist (P q) b≤(L+2)*r →
       IsCompact {y|riemannianEDistOf g q y≤ENNReal.ofReal (dist (P q) b/4)}) →
    (∀ q,riemannianEDistOf g p q≤ENNReal.ofReal ((2*L)*r) → a*r≤dist (P q) b → dist (P q) b≤(L+2)*r →
       dist (P q) b*surfaceCurvatureScale Y q≤K) →
    ∃ q:M,riemannianEDistOf g p q≤ENNReal.ofReal (L*r) ∧ f (P q-b)≤ -r := by
  obtain ⟨N,d,k,L,a,np,dp,kp,lp,ap,nd,step,geometry⟩:=tilted_frame_segment_has_annular_clearance ep
  refine ⟨a,a*k,L,ap,mul_pos ap kp,lp,?_⟩
  intro M _ _ _ _ _ _ _ g Y sm iso reg mn p b f fn P F r rp tilt ball curv
  obtain ⟨u,nu,sl⟩:=tilt
  obtain ⟨z,zh,margin,endpt⟩:=geometry (F p) f fn (P p) b rp u nu sl
  have nz:0<‖z‖:=zh ▸ mul_pos dp rp
  have one:(1:ℝ)≤N:=by exact_mod_cast np
  have dle:d≤L:=by rw [←nd];nlinarith [mul_le_mul_of_nonneg_right one dp.le]
  have cost:((N:ℝ)+1)*‖z‖≤(2*L)*r:=by rw [zh,←mul_assoc,add_mul,nd,one_mul];exact mul_le_mul_of_nonneg_right (by linarith) rp.le
  have bound (y:M) (hy:riemannianEDistOf g p y≤ENNReal.ofReal (((N:ℝ)+1)*‖z‖)) (lo:a*r≤dist (P y) b) (hi:dist (P y) b≤(L+2)*r):
      surfaceCurvatureScale Y y≤k/r:=by
    have curve:=curv y (hy.trans (ENNReal.ofReal_le_ofReal cost)) lo hi
    have h:=mul_le_mul_of_nonneg_right lo (surfaceCurvatureScale_nonnegative Y y)
    apply (le_div_iff₀ rp).2
    apply (le_of_mul_le_mul_left (a:=a) ?_ ap)
    nlinarith
  have compact (y:M) (hy:riemannianEDistOf g p y≤ENNReal.ofReal (((N:ℝ)+1)*‖z‖)) (lo:a*r≤dist (P y) b) (hi:dist (P y) b≤(L+2)*r):
      IsCompact {q|riemannianEDistOf g y q≤ENNReal.ofReal (2*‖z‖)}:=by
    apply (ball y (hy.trans (ENNReal.ofReal_le_ofReal cost)) lo hi).of_isClosed_subset (intrinsic_surface_closed_ball_isClosed g y (by positivity)) _
    intro q hq
    apply hq.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [zh]
    linarith [mul_le_mul_of_nonneg_right step rp.le]
  have sp:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) ∞ P:=coordinateToEuclidean.contDiff.contMDiff.comp sm
  have nonexp:=physical_position_nonexpanding_for_ordinary_metric g P sp (fun y v=>by rw [←real_inner_self_eq_norm_sq];exact (iso y v v).symm)
  have lip (x y:M):edist (P x) (P y)≤riemannianEDistOf g x y:=by
    simpa only [ENNReal.coe_one,one_mul,intrinsicSurfaceMetric_edist] using nonexp x y
  obtain ⟨q,_,_,distq,_,dx⟩:=actual_minimal_surface_tracks_straight_segment_in_annulus g Y sm iso reg mn p b z N (div_nonneg kp.le rp.le) nz lip compact bound margin
  refine ⟨q,?_,endpt (P q) dx⟩
  rwa [zh,←mul_assoc,nd] at distq
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.small_weighted_curvature_tilt_forces_physical_plane_crossing
