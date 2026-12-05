import TwoAxisHelicoid.PaperAlongAnyNegativeSecondaryCanonicalCoverTheWholePhysicalOriginalSurfaceInOneFixedBallAtEveryMarkIsEventuallyContainedInOneActualEmbeddedTangentGraph
import TwoAxisHelicoid.PaperGraphCompanionChordEstimate
import TwoAxisHelicoid.PaperRescaledCompanionEuclideanSpeed
noncomputable section
namespace TwoAxisHelicoid.Paper
open Matrix Set Function Filter Metric Topology Manifold Complex InnerProductSpace MeasureTheory
open scoped Topology RealInnerProductSpace ContDiff Manifold ENNReal
/-- Every actual original conjugate has a single local two-Lipschitz bound
on the physical marks in the moving observation. The bound compares any
two source points in the ball, not just a previously chosen pair. -/
theorem RegularCenteredMaterialTrack.negative_test_leaves_have_a_local_two_lipschitz_original_companion_chord_bound_for_every_pair_of_approximating_material_marks
    {s:PaperSurface}{q:ℕ→s.carrier}{b:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)(bp:∀i,0<b i)
    {ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν){F:ℂ→Fin 3→ℝ}{Ω:Set ℂ}(domain:Ω=univ ∨ Ω=ball (0:ℂ) 1)
    (track:RegularCenteredMaterialTrack q b l (coordinateToEuclidean ∘ F) Ω)
    (geom:∀z∈Ω,(∀j,HarmonicAt (fun w=>F w j) z) ∧ ConformalCoordinateDerivatives F z ∧ Injective (fderiv ℝ F z))
    (trial:∃φ:ℂ→ℝ,ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ⊆Ω ∧
      (∫z,planeGradientSq φ z-jacobiPotentialDensity F z*(φ z)^2)<0)
    (K:Set s.carrier)(C R:s.carrier→Fin 3→ℝ)
    (companion:∀(p:ℂ→s.carrier)(z:ℂ),p z∉K → DifferentiableAt ℝ (s.position ∘ p) z →
      DifferentiableAt ℝ (C ∘ p) z ∧ ∀v:ℂ,fderiv ℝ (C ∘ p) z v= -(R (p z) ⨯₃ fderiv ℝ (s.position ∘ p) z v) ∧
        ‖coordinateToEuclidean (fderiv ℝ (C ∘ p) z v)‖=‖coordinateToEuclidean (fderiv ℝ (s.position ∘ p) z v)‖):
    let Z:=fun i v=>coordinateToEuclidean (centeredCurvatureDilation s.position (q i) (b i) v)
    let X:=coordinateToEuclidean ∘ F
    let W:=fun i v=>b i • coordinateToEuclidean (C v)
    (∀x:E3,∀r:ℝ,∀ᶠ i in (l:Filter ℕ),∀v:s.carrier,dist (Z i v) x<r → v∉K) →
    ∀z∈Ω,∃r>0,∀ᶠ i in (l:Filter ℕ),∀u v:s.carrier,dist (Z i u) (X z)<r → dist (Z i v) (X z)<r →
      dist (W i u) (W i v)≤2*dist (Z i u) (Z i v) := by
  intro Z X W escape z iz
  let N:=ν ∘ coordinateToEuclidean ∘ s.position
  obtain ⟨_,unit,_⟩:=original_geometric_normal_in_physical_chart s rfl normal
  obtain ⟨r,B,D,rp,room,graphs⟩:=track.a_negative_canonical_cover_has_one_true_original_tangent_graph_containing_every_material_point_of_a_fixed_ball_at_each_mark finer bp normal domain geom trial z iz
  refine ⟨r,rp,?_⟩
  filter_upwards [graphs,escape (X z) (5*r)] with i graph esc u v un vn
  obtain ⟨G,all⟩:=graph u un
  let e:=normalReferencePlaneCoordinates (unit u)
  obtain ⟨w,iw,eq⟩:=all v vn
  let m:=e.symm w
  have im:m∈ball (0:ℂ) D:=by
    apply (normalReferencePlaneCoordinates_ball (unit u)).mp
    change e (e.symm w)∈ball 0 D
    rw [e.apply_symm_apply w]
    exact ball_subset_ball (show D/2≤D by linarith) iw
  have zero:(0:ℂ)∈ball (0:ℂ) D:=mem_ball_self (by linarith)
  let π:=G.complexParameter (unit u)
  let A:=G.complexPosition (unit u)
  let T:=fun p:s.carrier=>b i • coordinateToEuclidean (s.position p)
  let c:=T (q i)
  have shift(p:s.carrier):T p=Z i p+c:=by dsimp only [Z,c,T,centeredCurvatureDilation];rw [map_smul,map_sub,smul_sub,sub_add_cancel]
  have a(t:ℂ):A t=T (π t):=map_smul _ _ _
  have pz:π 0=u:=G.complexParameter_zero _
  have pm:π m=v:=by change G.parameter (e (e.symm w))=v;rw [e.apply_symm_apply,eq]
  let Y:=fun t=>coordinateToEuclidean (b i • C (π t))
  have y(t:ℂ):Y t=W i (π t):=map_smul _ _ _
  have bd(t:ℂ):dist (A t) (X z+c)=dist (Z i (π t)) (X z):=by rw [a,shift,dist_add_right]
  have est:=actual_tangent_companion_chord G (unit u) (F:=Y) (x:=X z+c) (r:=r) zero im
    (by rwa [bd,pz]) (by rwa [bd,pm]) (by
      intro t it close
      have dx:=(G.complexPosition_smooth (unit u) it).differentiableAt (by simp)
      obtain ⟨diff,law⟩:=raw_rescaled_euclidean_companion_speed s.position C R K companion (bp i).ne' π (esc _ (bd t ▸ close)) dx
      exact ⟨diff,fun v=>(law v).trans_le (G.complexPosition_speed (unit u) it v)⟩)
  change dist (Y 0) (Y m)≤2*dist (A 0) (A m) at est
  simpa only [y,a,pz,pm,shift,dist_add_right] using est
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.RegularCenteredMaterialTrack.negative_test_leaves_have_a_local_two_lipschitz_original_companion_chord_bound_for_every_pair_of_approximating_material_marks
