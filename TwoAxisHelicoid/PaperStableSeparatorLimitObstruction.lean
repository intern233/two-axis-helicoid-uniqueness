import TwoAxisHelicoid.PaperActualPlaneLimitCollision
import TwoAxisHelicoid.PaperPhysicalStableSeparatorFullPlane
import TwoAxisHelicoid.TwoAxisHalfspaceLamination

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Complex Filter Topology Metric Manifold InnerProductSpace Bundle
open scoped Topology ContDiff Manifold RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- An actual raw blowdown leaf realizing every positive height cannot coexist
with a radial-complete halfstable separator which is approached locally by
continuous maps disjoint from the original rescaled surfaces on the same filter. -/
theorem BlowdownRegularAtlas.no_radial_complete_halfstable_separator_limit
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} {S L:Set E3} (A:BlowdownRegularAtlas s a l S L)
    {x:E3} (reg:x∈L\S) {n:E3} (unit:‖n‖=1)
    (heights:∀t:ℝ,0<t→∃y∈A.leaf x,⟪y,n⟫=t)
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    [T2Space M] [SigmaCompactSpace M] [PathConnectedSpace M]
    (Y : M → Fin 3 → ℝ) (sm : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (im : ∀ p, Injective (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) Y p))
    (minimal : ∀ p, coordinateMeanCurvature (Y ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) p)=0)
    (positive : ∀ p,0<⟪coordinateToEuclidean (Y p),n⟫)
    (g rad : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M)
    (actual : ∀ p v w, g.inner p v w=
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) (coordinateToEuclidean ∘ Y) p v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) (coordinateToEuclidean ∘ Y) p w))
    (form : ∀ p v w,rad.inner p v w=(‖coordinateToEuclidean (Y p)‖^2)⁻¹*g.inner p v w)
    (complete : RiemannianMetricComplete rad) {k:ℝ} (half:1/2≤k)
    (stable : ∀ u:M→ℝ, ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ u → HasCompactSupport u →
      0 ≤ intrinsicJacobiEnergy g (fun p=>k*(-2*surfaceGaussianCurvature g p)) u)
    (traces:∀p:M, ∃(U:Set ℂ) (P:ℕ→ℂ→E3), IsOpen U ∧ (chartAt ℂ p) p∈U ∧ U⊆(chartAt ℂ p).target ∧
      (∀ K,IsCompact K→K⊆U→∀ᶠ j in (l:Filter ℕ),ContinuousOn (P j) K) ∧
      TendstoLocallyUniformlyOn P (coordinateToEuclidean ∘ Y ∘ (chartAt ℂ p).symm) (l:Filter ℕ) U ∧
      ∀ᶠ j in (l:Filter ℕ),∀w∈U,∀q:s.carrier,P j w≠a j • coordinateToEuclidean (s.position q)) :
    False:=by
  obtain ⟨_,h,hp,full⟩:=radial_complete_halfstable_minimal_immersion_fills_plane Y sm im minimal unit positive g rad actual form complete half stable
  obtain ⟨y,yl,hy⟩:=heights h hp
  have hit:y∈range (coordinateToEuclidean ∘ Y):=full ▸ hy
  obtain ⟨p,py⟩:=hit
  let yL:IntrinsicBlowdownLeaf A x:=⟨y,yl⟩
  obtain ⟨T,_,_,axis⟩:=exists_orthogonal_frame_sending_normal_to_e3 unit
  let E:=surfaceCartesianEquiv.trans T
  have coord(v:E3):E v 2=⟪v,n⟫:=axis v
  have varies:∃u v:IntrinsicBlowdownLeaf A x,E u.position 2≠E v.position 2:=by
    obtain ⟨v,m1,h1⟩:=heights 1 one_pos
    obtain ⟨w,m2,h2⟩:=heights 2 (by norm_num)
    refine ⟨⟨v,m1⟩,⟨w,m2⟩,?_⟩
    change E v 2≠E w 2
    rw [coord,coord,h1,h2];norm_num
  obtain ⟨U,P,op,mem,sub,ct,limit,avoid⟩:=traces p
  let e:=chartAt ℂ p
  let Z:=coordinateToEuclidean ∘ Y ∘ e.symm
  have geom:=smooth_surface_regular_manifold_chart sm im p
  have sz:ContDiffOn ℝ 1 Z U:=fun w hw=>((coordinateToEuclidean.contDiff.contDiffAt.comp w (geom w (sub hw)).1).of_le (by simp : (1:WithTop ℕ∞)≤∞)).contDiffWithinAt
  have iz:Injective (fderiv ℝ Z (e p)):=by
    have data:=geom _ (sub mem)
    have eq:fderiv ℝ Z (e p)=coordinateToEuclidean.toContinuousLinearMap.comp (fderiv ℝ (Y ∘ e.symm) (e p)):=
      (coordinateToEuclidean.toContinuousLinearMap.hasFDerivAt.comp _ (data.1.differentiableAt (by simp)).hasFDerivAt).fderiv
    rw [eq]
    exact surfaceCartesianEquiv.symm.injective.comp data.2
  have yc:Z (e p)=yL.position:=by
    change coordinateToEuclidean (Y (e.symm (e p)))=y
    rw [e.left_inv (mem_chart_source ℂ p)];exact py
  have plane(w:ℂ)(_hw:w∈U):E (Z w) 2=E yL.position 2:=by
    rw [coord,coord]
    have inRange:Z w∈range (coordinateToEuclidean ∘ Y):=mem_range_self (e.symm w)
    rw [full] at inRange
    exact inRange.trans hy.symm
  have collision:=A.actual_surfaces_meet_local_planar_limit reg E varies yL op mem Z sz iz yc plane P ct limit
  obtain ⟨j,⟨w,wu,q,touch⟩,no⟩:=(collision.and avoid).exists
  exact no w wu q touch

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.no_radial_complete_halfstable_separator_limit

