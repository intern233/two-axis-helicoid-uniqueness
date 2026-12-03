import TwoAxisHelicoid.PaperThinSeparatorAffineHalfspace
import TwoAxisHelicoid.TubeNearestPoint
import TwoAxisHelicoid.OneSidedDiskCurvature
import TwoAxisHelicoid.MinimalDiskShapeNorm
import TwoAxisHelicoid.MinimalSurfaceCurvatureScale
namespace TwoAxisHelicoid.Paper
open Complex Set Function Metric Filter Topology
open scoped Topology ContDiff Manifold RealInnerProductSpace
noncomputable section
local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- The ordinary geometric data of a regular ball cut on the first surface. -/
def regularDiskCutAt {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    (Y : M → Fin 3 → ℝ) (c : E3) (ρ : ℝ) : Prop :=
  let X := coordinateToEuclidean ∘ Y
  (∀ q : M,dist (X q) c=ρ → ∃ p : M,q∈(chartAt ℂ p).source ∧ ∃ v : ℂ,
      ⟪coordinateToEuclidean (fderiv ℝ (Y ∘ (chartAt ℂ p).symm) (chartAt ℂ p q) v),c-X q⟫≠0) ∧
    ∀ p : M, X p∈ball c ρ → let V:=connectedComponentIn (X ⁻¹' ball c ρ) p
      (∀ q∈frontier V,X q∈sphere c ρ) ∧ ∃ D : closedBall (0:ℂ) 1 ≃ₜ closure V,
        ∀ z, z.val∈ball (0:ℂ) 1 ↔ (D z).val∈V

/-- An actual flat graph in the complement lets one apply CM IV 0.2 to
a transverse cut centered at a small translate of the graph center. -/
theorem flat_complement_graph_implies_center_curvature (cm : OneSidedEmbeddedMinimalDiskEstimate)
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} (emb : IsClosedEmbedding Y) (reg : ∀ p,RegularImmersionChart Y (chartAt ℂ p))
    (minim : ∀ p, coordinateMeanCurvature (Y ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) p)=0)
    {p : M} {c : E3} {a r h : ℝ} (rp : 0<r) (ap : 0<a) (hn : 0≤h)
    (fit : 4*a+h<r) (hit : 4*a+h<cm.choose*r)
    (mark : coordinateToEuclidean (Y p)∈ball c a)
    (cuts : ∀ d∈ball c r,∃ ρ∈Ioo (2*r) (3*r),regularDiskCutAt Y d ρ)
    {n : E3} (unit : ‖n‖=1) {G : normalReferencePlane n → E3}
    (center : G 0∈ball c (3*a)) (graph : ∀ u∈ball (0:normalReferencePlane n) (8*r),
      G u∉range (coordinateToEuclidean ∘ Y) ∧
      (normalReferencePlane n).orthogonalProjectionOnto (G u-G 0)=u ∧
      ContDiffAt ℝ ∞ G u ∧ |⟪n,G u-G 0⟫|≤h) : surfaceCurvatureScale Y p≤r⁻¹ := by
  let X := coordinateToEuclidean ∘ Y
  let _ : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace ℂ _
  let W := connectedComponentIn (X ⁻¹' ball c (6*r)) p
  have cX := (tube_surface_isEmbedding emb).continuous
  have proj (x : M) (hx : x∈W) : (normalReferencePlane n).orthogonalProjectionOnto (X x-G 0) ∈ ball 0 (8*r) := by
    have in6 : dist (X x) c<6*r := connectedComponentIn_subset (X ⁻¹' ball c (6*r)) p hx
    have tr := dist_triangle (X x) c (G 0)
    rw [dist_comm c (G 0)] at tr
    have pn := (normalReferencePlane n).norm_orthogonalProjectionOnto_apply_le (X x-G 0)
    rw [←dist_eq_norm] at pn
    rw [mem_ball_zero_iff]
    linarith [mem_ball.mp center]
  have away (x : M) (_hx : x∈W) (u) (hu : u∈ball (0:normalReferencePlane n) (8*r)) : X x≠G u :=
    fun eq => (graph u hu).1 ⟨x,eq⟩
  obtain ⟨ν,ori,side⟩ := connected_patch_one_side_of_thin_graph isPreconnected_connectedComponentIn cX.continuousOn
    unit (fun u hu => (graph u hu).2.2.1.continuousAt.continuousWithinAt) (fun u hu => (graph u hu).2.1)
    (fun u hu => (graph u hu).2.2.2) proj away
  have uν : ‖ν‖=1 := by rcases ori with e|e <;> simp [e,unit]
  let d:=G 0-h • ν
  have step : dist d (G 0)=h := by simp [d,norm_smul,Real.norm_eq_abs,abs_of_nonneg hn,uν]
  have dc : dist d c < h+3*a :=
    (dist_triangle d (G 0) c).trans_lt (by rw [step]; linarith [mem_ball.mp center])
  have mark_d : dist (X p) d<4*a+h := by
    have tr := dist_triangle (X p) c d
    rw [dist_comm c d] at tr
    have mp : dist (X p) c<a := mark
    linarith
  obtain ⟨ρ,limits,tr,disc⟩ := cuts d (show dist d c<r by linarith)
  let U := connectedComponentIn (X ⁻¹' ball d ρ) p
  have pin : X p∈ball d ρ := show dist (X p) d<ρ by linarith [limits.1]
  have pu : p∈U := mem_connectedComponentIn pin
  obtain ⟨edge,D,ident⟩ := disc p pin
  have Uopen : IsOpen U := (isOpen_ball.preimage cX).connectedComponentIn
  have incl : U ⊆ X ⁻¹' ball d ρ := connectedComponentIn_subset _ _
  have cl : closure U ⊆ X ⁻¹' closedBall d ρ :=
    closure_minimal (incl.trans (preimage_mono ball_subset_closedBall)) (isClosed_closedBall.preimage cX)
  have cw : closure U ⊆ W := by
    apply isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn (subset_closure pu)
    intro x hx
    have e : dist (X x) d≤ρ := cl hx
    change dist (X x) c<6*r
    linarith [dist_triangle (X x) d c,limits.2]
  have hs x (hx : x∈closure U) : 0<⟪X x-d,ν⟫ := positive_halfspace_of_tangent_bound uν side x (cw hx)
  let s:=ρ/2
  have sr : r<s := by dsimp [s]; linarith [limits.1]
  have sp : 0<s := rp.trans sr
  have ds : 2*s=ρ := by dsimp [s]; ring
  have pinS : p∈U ∩ X ⁻¹' ball d s := ⟨pu,show dist (X p) d<s by linarith⟩
  have pinE : X p∈ball d (cm.choose*s) := by
    change dist (X p) d<cm.choose*s
    exact ((mark_d.trans hit).trans (mul_lt_mul_of_pos_left sr cm.choose_spec.1))
  have out := cm.choose_spec.2 M Y emb reg minim U d ν s sp uν Uopen
    (by rw [ds]; exact incl) (by rw [ds]; exact edge) (fun x hx => tr x (mem_sphere.mp (edge x hx)))
    ⟨D,ident⟩ hs p pinS ⟨p,mem_connectedComponentIn pinS,pinE⟩
  obtain ⟨u,v,hu,hv,orth⟩ := immersed_chart_has_orthonormal_directions ((reg p) _ (mem_chart_target ℂ p)).2
  have bound := out u v hu hv orth
  have eq := minimal_chart_squared_shape_norm (reg p) (mem_chart_target ℂ p) (minim p) hu hv
  have k : 0≤-(chartGaussianCurvature (Y ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) p)) := by
    have a₁ := sq_nonneg (‖fderiv ℝ (euclideanUnitChartNormal (Y ∘ (chartAt ℂ p).symm)) ((chartAt ℂ p) p) u‖)
    have a₂ := sq_nonneg (‖fderiv ℝ (euclideanUnitChartNormal (Y ∘ (chartAt ℂ p).symm)) ((chartAt ℂ p) p) v‖)
    dsimp only at eq; nlinarith
  have sq : (surfaceCurvatureScale Y p)^2= -(chartGaussianCurvature (Y ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) p)) :=
    Real.sq_sqrt k
  dsimp only at eq bound
  apply le_trans _ (inv_anti₀ rp sr.le)
  nlinarith [surfaceCurvatureScale_nonnegative Y p, inv_pos.mpr sp]
end
end TwoAxisHelicoid.Paper
