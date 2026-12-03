import TwoAxisHelicoid.PaperTwoNearSheetsCenterCurvature
import TwoAxisHelicoid.PaperRawThirdAxisPairedDisks
import TwoAxisHelicoid.OneSidedDiskCurvatureUnconditional
import TwoAxisHelicoid.PaperCenteredEndDisks
namespace TwoAxisHelicoid.Paper
open Complex Set Function Metric Filter Topology
open scoped Topology ContDiff Manifold RealInnerProductSpace
noncomputable section

/-- A point close to the distant third axis has curvature bounded by the
inverse ball radius. Inputs are the raw minimal punctured torus and its
two actual complete straight axes. No lamination, external curvature
estimate, graphical asymptotic, or normalization of a height is assumed. -/
theorem raw_third_axis_near_center_curvature (s : PaperSurface)
    (horizontal : ∀ t : ℝ, (![t,0,0] : Fin 3→ℝ)∈range s.position)
    (vertical : ∀ t : ℝ, (![0,0,t] : Fin 3→ℝ)∈range s.position) :
    let X:=coordinateToEuclidean ∘ s.position
    ∃ D C k : ℝ, 0<D ∧ 1<C ∧ 0<k ∧ ∀ t r : ℝ,0<r → D+C*r≤|t| →
      ∀ p : s.carrier, dist (X p) (coordinateToEuclidean ![0,t,0])<k*r →
        surfaceCurvatureScale s.position p≤r⁻¹ := by
  intro X
  let _ : SecondCountableTopology s.carrier := s.closedEmbedding.isEmbedding.secondCountableTopology
  let _ := punctured_torus_is_path_connected s.modelTorus
  let _ : PathConnectedSpace s.carrier := s.topologicalType.symm.pathConnectedSpace
  obtain ⟨k,A,kp,ks,Ap,bound⟩ := two_near_sheets_center_curvature paper_unconditional_one_sided_disk_estimate
  obtain ⟨D,J,Dp,_,_,pairs⟩ := raw_third_axis_exterior_ball_paired_disks s horizontal vertical
  obtain ⟨B,Bp,cut⟩ := paper_transverse_ball_closed_disks_outside_fixed_core s
    (ContinuousLinearEquiv.refl ℝ (Fin 3→ℝ))
  have cuts (c : E3) {a b : ℝ} (ap : 0<a) (ab : a<b) (safe : B+b≤‖c‖) :
      ∃ ρ∈Ioo a b,regularDiskCutAt s.position c ρ := by
    obtain ⟨ρ,limits,transv⟩ := minimal_surface_exists_regular_radius s.regular_charts s.minimal c ap.le ab
    exact ⟨ρ,limits,transv,cut ρ (ap.trans limits.1) c (by linarith [limits.2]) transv⟩
  refine ⟨max D B,2*A+5,k,lt_of_lt_of_le Dp (le_max_left _ _),by linarith,kp,?_⟩
  intro t r rp far p near
  let c:=coordinateToEuclidean ![0,t,0]
  have nc : ‖c‖=|t| := by
    apply (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp
    rw [norm_coord_sq,sq_abs];simp
  have ar : r<A*r := by nlinarith [mul_lt_mul_of_pos_right Ap rp]
  have big : B+2*A*r≤‖c‖ := by rw [nc]; nlinarith [le_max_right D B]
  obtain ⟨R,limits,cutR⟩ := cuts c (show 0<A*r by positivity) (show A*r<2*A*r by nlinarith) big
  have ballRoom : D+R≤|t| := by nlinarith [limits.2,le_max_left D B]
  have pIn : X p∈ball c R := by change dist (X p) c<R; nlinarith [mul_le_mul_of_nonneg_right ks rp.le,limits.1]
  obtain ⟨same,_,disj,_,_⟩ := pairs t R ballRoom p pIn
  have qIn : X (J p)∈ball c (k*r) := by change dist (X (J p)) c<k*r; exact same.trans_lt near
  have qr : X (J p)∈ball c R := by rw [mem_ball,same]; exact pIn
  have separated : J p∉connectedComponentIn (X ⁻¹' ball c R) p := fun e =>
    Set.disjoint_left.mp disj e (mem_connectedComponentIn qr)
  refine bound s.closedEmbedding s.regular_charts s.minimal rp limits.1 cutR near qIn separated
    (fun m _ => PathConnectedSpace.joined (J p) m) ?_
  intro d hd
  apply cuts d (by positivity : 0<2*r) (by linarith : 2*r<3*r)
  have separation : ‖c‖≤‖d‖+dist d c := by
    have tr := dist_triangle c d 0
    simpa [dist_comm c d,add_comm] using tr
  rw [nc] at separation
  nlinarith [mem_ball.mp hd,le_max_right D B]

/-- The normalized curvature is uniformly bounded throughout an open cone
about either ray of the third axis, for the very same raw original surface. -/
theorem raw_third_axis_relative_cone_curvature (s : PaperSurface)
    (horizontal : ∀ t : ℝ, (![t,0,0] : Fin 3→ℝ)∈range s.position)
    (vertical : ∀ t : ℝ, (![0,0,t] : Fin 3→ℝ)∈range s.position) :
    let X:=coordinateToEuclidean ∘ s.position
    ∃ T δ K : ℝ,0<T ∧ 0<δ ∧ 0<K ∧ ∀ t : ℝ,T≤|t| → ∀ p : s.carrier,
      dist (X p) (coordinateToEuclidean ![0,t,0])<δ*|t| → |t| * surfaceCurvatureScale s.position p≤K := by
  intro X
  obtain ⟨D,C,k,Dp,Cp,kp,est⟩ := raw_third_axis_near_center_curvature s horizontal vertical
  have hC : 0<C := by linarith
  refine ⟨2*D,k/(2*C),2*C,by positivity,by positivity,by positivity,?_⟩
  intro t ht p hp
  have tabs : 0 < |t| := by linarith
  let r:=|t|/(2*C)
  have rp : 0<r := div_pos tabs (by positivity)
  have Cr : (2*C)*r=|t| := by dsimp [r]; field_simp
  have far : D+C*r≤|t| := by nlinarith
  have mark : dist (X p) (coordinateToEuclidean ![0,t,0])<k*r := by
    convert hp using 1
    dsimp [r]
    ring
  have h := est t r rp far p mark
  have upper : surfaceCurvatureScale s.position p≤(2*C)/|t| := by
    simpa only [r,inv_div] using h
  exact (le_div_iff₀' tabs).mp upper
end
end TwoAxisHelicoid.Paper
