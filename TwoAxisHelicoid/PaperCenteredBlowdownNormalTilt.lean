import TwoAxisHelicoid.PaperCenteredLimitPatchAlong
import TwoAxisHelicoid.PaperBlowdownLaminationLeaves
import TwoAxisHelicoid.PaperGeometricUnitNormalCore
import TwoAxisHelicoid.PaperStereographicGauss

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter Metric Topology InnerProductSpace
open scoped Topology Manifold ContDiff RealInnerProductSpace

/-- Tangent planes converging in two independent horizontal directions
force the unoriented vertical normal tilt to zero. The chosen normal
may change sign along the sequence. -/
theorem normal_tilt_of_two_horizontal_limits {ι : Type*} {l : Filter ι}
    (n : ι → E3) (unit : ∀ i, ‖n i‖=1)
    (U V : ι → E3)
    (lu : Tendsto U l (𝓝 (coordinateToEuclidean ![1,0,0])))
    (lv : Tendsto V l (𝓝 (coordinateToEuclidean ![0,1,0])))
    (per : ∀ᶠ i in l, ⟪U i,n i⟫_ℝ=0 ∧ ⟪V i,n i⟫_ℝ=0) :
    Tendsto (fun i => Real.sqrt (1-(n i 2)^2)) l (𝓝 0) := by
  have dot {u : E3} {v : ι → E3} (lim : Tendsto v l (𝓝 u)) (orth : ∀ᶠ i in l, ⟪v i,n i⟫_ℝ=0) :
      Tendsto (fun i => ⟪u,n i⟫_ℝ) l (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε ep
    filter_upwards [(Metric.tendsto_nhds.mp lim) ε ep,orth] with i small zo
    have bound := abs_real_inner_le_norm (u-v i) (n i)
    rw [inner_sub_left,zo,sub_zero,unit,mul_one] at bound
    rw [Real.dist_eq,sub_zero]
    exact bound.trans_lt (by rw [← dist_eq_norm,dist_comm]; exact small)
  have ux := dot lu (per.mono fun i h => h.1)
  have vy := dot lv (per.mono fun i h => h.2)
  have ux' : Tendsto (fun i => n i 0) l (𝓝 0) := by
    simpa [PiLp.inner_apply,Fin.sum_univ_three,Real.inner_apply,coordinateToEuclidean] using ux
  have vy' : Tendsto (fun i => n i 1) l (𝓝 0) := by
    simpa [PiLp.inner_apply,Fin.sum_univ_three,Real.inner_apply,coordinateToEuclidean] using vy
  have sum : Tendsto (fun i => (n i 0)^2+(n i 1)^2) l (𝓝 0) := by simpa using (ux'.pow 2).add (vy'.pow 2)
  have eq : (fun i => 1-(n i 2)^2)=(fun i => (n i 0)^2+(n i 1)^2) := funext fun i => by
    linarith [unit_normal_coordinate_sq (unit i)]
  have rt := Real.continuous_sqrt.continuousAt.tendsto.comp sum
  change Tendsto (Real.sqrt ∘ fun i => 1-(n i 2)^2) l (𝓝 0)
  rw [eq]
  simpa only [Real.sqrt_zero] using rt

/-- At an actual sequence of physical points converging under dilation
to a regular point of a raw blowdown atlas, a horizontal tangent plane
of the limit gives normal decay along that *same* sequence; the patch
is explicitly centered at the input points. -/
theorem actual_normal_tilt_at_regular_horizontal_blowdown (s : PaperSurface)
    {N : E3 → E3} (normal : IsGeometricUnitNormalField s.image N)
    {l : Ultrafilter ℕ} (finer : (l:Filter ℕ)≤atTop) {a : ℕ → ℝ}
    {S L : Set E3} (A : BlowdownRegularAtlas s a l S L) (p : ℕ → s.carrier) {x : E3}
    (lim : Tendsto (fun n => a n • coordinateToEuclidean (s.position (p n))) atTop (𝓝 x))
    (regular : x∈L \ S)
    (localBound : ∃ V∈𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier, a n • coordinateToEuclidean (s.position q)∈V →
      surfaceCurvatureScale (fun w => a n • s.position w) q≤B)
    (outside : ∀ y∉L,∃ U∈𝓝 y, ∀ᶠ n in atTop,∀ q:s.carrier, a n • coordinateToEuclidean (s.position q)∉U)
    (horizontal₁ : (![1,0,0] : Fin 3 → ℝ) ∈ A.tangentPlane x)
    (horizontal₂ : (![0,1,0] : Fin 3 → ℝ) ∈ A.tangentPlane x) :
    Tendsto (fun n => Real.sqrt (1-(N (coordinateToEuclidean (s.position (p n))) 2)^2)) (l:Filter ℕ) (𝓝 0) := by
  obtain ⟨O,ox,B,bound⟩ := localBound
  obtain ⟨ψ,P,cent,pt,an,hm,jets,dd,vl,dl⟩ := paper_regular_centered_limit_patch_along s l finer a A.positive p lim ox B bound outside
  let Q : ActualRegularLimitPatch s a l L x := ⟨ψ,P,pt,an,hm,fun z hz => (jets z hz).1,
    fun z hz => (jets z hz).2.1,fun z hz => (jets z hz).2.2,dd,vl,dl⟩
  have z0 : (0:ℂ)∈ball 0 (1/4096) := mem_ball_self (by norm_num)
  have plane := A.tangentPlane_eq_of_patch regular Q z0 pt
  obtain ⟨u,hu⟩ := (show (![1,0,0]:Fin 3 → ℝ) ∈ (fderiv ℝ P 0).range from plane.symm ▸ horizontal₁)
  obtain ⟨v,hv⟩ := (show (![0,1,0]:Fin 3 → ℝ) ∈ (fderiv ℝ P 0).range from plane.symm ▸ horizontal₂)
  change fderiv ℝ P 0 u = (![1,0,0] : Fin 3 → ℝ) at hu
  change fderiv ℝ P 0 v = (![0,1,0] : Fin 3 → ℝ) at hv
  let Y (n : ℕ) := fun w => a n • s.position (ψ n w)
  let T (n : ℕ) := fderiv ℝ (Y n) 0
  let normField (n : ℕ) := N (coordinateToEuclidean (s.position (p n)))
  let d (w : ℂ) (n : ℕ) := coordinateToEuclidean (T n w)
  have cv (w : ℂ) : Tendsto (d w) (l:Filter ℕ) (𝓝 (coordinateToEuclidean (fderiv ℝ P 0 w))) := by
    have ev : Continuous (fun t : ℂ →L[ℝ] (Fin 3 → ℝ) => t w) := continuous_id.clm_apply continuous_const
    exact coordinateToEuclidean.continuous.continuousAt.tendsto.comp (ev.continuousAt.tendsto.comp (dl.tendsto_at z0))
  have orth (w : ℂ) : ∀ᶠ n in (l:Filter ℕ), ⟪d w n,normField n⟫_ℝ=0 := by
    filter_upwards [finer cent] with n eq
    let X := fun z => coordinateToEuclidean (s.position (ψ n z))
    have der : HasFDerivAt X ((a n)⁻¹ • coordinateToEuclidean.comp (T n)) 0 := by
      have h := (coordinateToEuclidean.hasFDerivAt.comp 0 (dd n 0 z0).hasFDerivAt).const_smul (a n)⁻¹
      change HasFDerivAt (fun z => (a n)⁻¹ • coordinateToEuclidean (a n • s.position (ψ n z))) _ 0 at h
      simpa only [map_smul,smul_smul,inv_mul_cancel₀ (A.positive n).ne',one_smul] using h
    have o := normal.perpendicular X 0 _ der (.of_forall fun z => ⟨ψ n z,rfl⟩) w
    change ⟪(a n)⁻¹ • d w n,N (coordinateToEuclidean (s.position (ψ n 0)))⟫_ℝ=0 at o
    rw [eq,real_inner_smul_left] at o
    exact (mul_eq_zero.mp o).resolve_left (inv_ne_zero (A.positive n).ne')
  apply normal_tilt_of_two_horizontal_limits normField
    (fun n => normal.unit _ ⟨p n,rfl⟩) (d u) (d v)
    (by simpa only [hu] using cv u) (by simpa only [hv] using cv v) ((orth u).and (orth v))

end TwoAxisHelicoid.Paper
