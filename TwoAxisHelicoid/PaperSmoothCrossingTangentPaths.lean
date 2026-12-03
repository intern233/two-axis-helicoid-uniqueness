import TwoAxisHelicoid.PaperSurfaceTransverseCurveResolution

/-! The four actual tangent paths for a transverse crossing, with coinciding cut frames. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Metric Filter Topology
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 2000000

def crossingFrame (g : ℝ → ℂ) (scale t : ℝ) : ℂ × ℂ := (g t,(scale:ℂ)*deriv g t)

private theorem derivContinuous {g : ℝ → ℂ} {t : ℝ} (hs : ContDiffAt ℝ ∞ g t) :
    ContinuousAt (deriv g) t := by
  exact (hs.fderiv_right (m:=0) (by simp)).continuousAt.clm_apply
    (continuousAt_const (y:=(1:ℝ)))

private theorem frameContinuous {g : ℝ → ℂ} {t : ℝ} (hs : ContDiffAt ℝ ∞ g t) (a : ℝ) :
    ContinuousAt (crossingFrame g a) t :=
  hs.continuousAt.prodMk (continuousAt_const.mul (derivContinuous hs))

private def crossingRangePath {A : Type} [TopologicalSpace A] (f : unitInterval → A)
    (cf : Continuous f) {a b : A} (h0 : f 0=a) (h1 : f 1=b) : Path a b := ⟨⟨f,cf⟩,h0,h1⟩

def crossingOldTime (δ : ℝ) (t : unitInterval) : ℝ := (4*t.1-2)*δ
def crossingNewTime (t : unitInterval) : ℝ := 3*t.1-1
private theorem oldTime_continuous (δ : ℝ) : Continuous (crossingOldTime δ) := by unfold crossingOldTime; fun_prop
private theorem newTime_continuous : Continuous crossingNewTime := by unfold crossingNewTime; fun_prop

structure CrossingTangentPaths (u v : ℝ → ℂ) (D : Set ℂ) where
  resolution : LocalOrientedCrossingResolution u v D
  old₁ : Path (crossingFrame u resolution.scale (-2*resolution.scale))
    (crossingFrame u resolution.scale (2*resolution.scale))
  old₂ : Path (crossingFrame v resolution.scale (-2*resolution.scale))
    (crossingFrame v resolution.scale (2*resolution.scale))
  new₁ : Path (crossingFrame u resolution.scale (-2*resolution.scale))
    (crossingFrame v resolution.scale (2*resolution.scale))
  new₂ : Path (crossingFrame v resolution.scale (-2*resolution.scale))
    (crossingFrame u resolution.scale (2*resolution.scale))
  old₁_eq : ∀ t,old₁ t=crossingFrame u resolution.scale (crossingOldTime resolution.scale t)
  old₂_eq : ∀ t,old₂ t=crossingFrame v resolution.scale (crossingOldTime resolution.scale t)
  new₁_eq : ∀ t,new₁ t=crossingFrame resolution.first 1 (crossingNewTime t)
  new₂_eq : ∀ t,new₂ t=crossingFrame resolution.second 1 (crossingNewTime t)
  old₁_range : range old₁ ⊆ D ×ˢ crossingTangentCone (deriv u 0) (deriv v 0)
  old₂_range : range old₂ ⊆ D ×ˢ crossingTangentCone (deriv u 0) (deriv v 0)
  new₁_range : range new₁ ⊆ D ×ˢ crossingTangentCone (deriv u 0) (deriv v 0)
  new₂_range : range new₂ ⊆ D ×ˢ crossingTangentCone (deriv u 0) (deriv v 0)

private theorem crossingFrame_left {g u : ℝ → ℂ} {δ : ℝ}
    (heq : ∀ t : ℝ,t≤0 → g t=u (δ*(t-1))) (hu : DifferentiableAt ℝ u (-2*δ)) :
    crossingFrame g 1 (-1) = crossingFrame u δ (-2*δ) := by
  have eq : g =ᶠ[𝓝 (-1:ℝ)] (fun t => u (δ*(t-1))) :=
    (gt_mem_nhds (show (-1:ℝ)<0 by norm_num)).mono (fun t ht => heq t ht.le)
  have inner := ((hasDerivAt_id (-1:ℝ)).sub_const 1).const_mul δ
  have hdu : HasDerivAt u (deriv u (-2*δ)) (δ*((-1)-1)) := by convert hu.hasDerivAt using 1 <;> ring
  have d := hdu.scomp (-1:ℝ) inner
  apply Prod.ext
  · change g (-1)=u (-2*δ)
    rw [heq _ (by norm_num)]; congr 1 <;> ring
  · change (1:ℂ)*deriv g (-1)=(δ:ℂ)*deriv u (-2*δ)
    rw [one_mul,eq.deriv_eq]
    simpa only [Function.comp_def,id_eq,mul_one,Complex.real_smul] using d.deriv

private theorem crossingFrame_right {g v : ℝ → ℂ} {δ : ℝ}
    (heq : ∀ t : ℝ,1≤t → g t=v (δ*t)) (hv : DifferentiableAt ℝ v (2*δ)) :
    crossingFrame g 1 2 = crossingFrame v δ (2*δ) := by
  have eq : g =ᶠ[𝓝 (2:ℝ)] (fun t => v (δ*t)) :=
    (lt_mem_nhds (show (1:ℝ)<2 by norm_num)).mono (fun t ht => heq t ht.le)
  have inner := (hasDerivAt_id (2:ℝ)).const_mul δ
  have hdv : HasDerivAt v (deriv v (2*δ)) (δ*2) := by convert hv.hasDerivAt using 1 <;> ring
  have d := hdv.scomp (2:ℝ) inner
  apply Prod.ext
  · change g 2=v (2*δ)
    rw [heq _ (by norm_num)]; congr 1 <;> ring
  · change (1:ℂ)*deriv g 2=(δ:ℂ)*deriv v (2*δ)
    rw [one_mul,eq.deriv_eq]
    simpa only [Function.comp_def,id_eq,mul_one,Complex.real_smul] using d.deriv

/-- All four paths in the actual coordinate tangent bundle are constructed from the two
original curves and the constructed smooth reconnection. Endpoints agree as points AND
velocities. Every velocity lies in the same convex cone missing zero. -/
theorem transverse_germs_have_tangent_reconnection_paths {u v : ℝ → ℂ} {U V : Set ℝ}
    (ou : IsOpen U) (ov : IsOpen V) (zu : (0:ℝ)∈U) (zv : (0:ℝ)∈V)
    (hu : ContDiffOn ℝ ∞ u U) (hv : ContDiffOn ℝ ∞ v V)
    (D : Set ℂ) (hD : D ∈ 𝓝 (u 0)) (hcross : u 0=v 0)
    (transverse : crossingDeterminant (deriv u 0) (deriv v 0)≠0)
    (upper : ℝ) (hupp : 0<upper) :
    ∃ P : CrossingTangentPaths u v D,P.resolution.scale<upper := by
  let C := crossingTangentCone (deriv u 0) (deriv v 0)
  have op : IsOpen C := crossingTangentCone_open _ _
  obtain ⟨uc,vc⟩ := crossingTangentCone_directions transverse
  have su (s : ℝ) (h : s∈U) := hu.contDiffAt (ou.mem_nhds h)
  have sv (s : ℝ) (h : s∈V) := hv.contDiffAt (ov.mem_nhds h)
  have good : (U∩V) ∩ ((u ⁻¹' D ∩ v ⁻¹' D) ∩ ((deriv u ⁻¹' C) ∩ (deriv v ⁻¹' C))) ∈ 𝓝 (0:ℝ) :=
    inter_mem ((ou.inter ov).mem_nhds ⟨zu,zv⟩) (inter_mem
      (inter_mem ((su 0 zu).continuousAt hD) ((sv 0 zv).continuousAt (hcross ▸ hD)))
      (inter_mem (derivContinuous (su 0 zu) (op.mem_nhds uc)) (derivContinuous (sv 0 zv) (op.mem_nhds vc))))
  obtain ⟨ε,ep,inc⟩ := Metric.mem_nhds_iff.mp good
  obtain ⟨R,small⟩ := regular_transverse_germs_have_local_resolution_at_scale ou ov zu zv hu hv D hD hcross transverse
    (min upper (ε/3)) (lt_min hupp (by positivity))
  let δ := R.scale
  have pos : 0<δ := R.scale_pos
  have se : δ<ε/3 := small.trans_le (min_le_right _ _)
  have near (s : ℝ) (h : s∈Icc (-2*δ) (2*δ)) : s∈(U∩V) ∩ ((u ⁻¹' D ∩ v ⁻¹' D) ∩ ((deriv u ⁻¹' C) ∩ (deriv v ⁻¹' C))) := by
    apply inc
    rw [mem_ball,Real.dist_eq,sub_zero,abs_lt]
    constructor <;> linarith [h.1,h.2]
  have lo : -2*δ∈Icc (-2*δ) (2*δ) := ⟨le_rfl,by linarith⟩
  have hi : 2*δ∈Icc (-2*δ) (2*δ) := ⟨by linarith,le_rfl⟩
  have oz (t : unitInterval) : crossingOldTime δ t ∈ Icc (-2*δ) (2*δ) := by
    unfold crossingOldTime; constructor <;> nlinarith [mul_nonneg t.2.1 pos.le,mul_nonneg (sub_nonneg.mpr t.2.2) pos.le]
  have nz (t : unitInterval) : crossingNewTime t ∈ Icc (-1:ℝ) 2 := by
    unfold crossingNewTime; constructor <;> linarith [t.2.1,t.2.2]
  have mulmem {z : ℂ} (h : z∈C) : (δ:ℂ)*z∈C := by
    change 0<crossingConeFunctional (deriv u 0) (deriv v 0) z at h
    change 0<crossingConeFunctional (deriv u 0) (deriv v 0) ((δ:ℂ)*z)
    rw [← Complex.real_smul,map_smul,smul_eq_mul]
    exact mul_pos pos h
  let O (g : ℝ → ℂ) := fun t : unitInterval => crossingFrame g δ (crossingOldTime δ t)
  let N (g : ℝ → ℂ) := fun t : unitInterval => crossingFrame g 1 (crossingNewTime t)
  have cold (g : ℝ → ℂ) (h : ∀ t : unitInterval,ContDiffAt ℝ ∞ g (crossingOldTime δ t)) : Continuous (O g) :=
    continuous_iff_continuousAt.mpr (fun t => (frameContinuous (h t) δ).comp (oldTime_continuous δ).continuousAt)
  have cnew (g : ℝ → ℂ) (h : ∀ t∈Icc (-1:ℝ) 2,ContDiffAt ℝ ∞ g t) : Continuous (N g) :=
    continuous_iff_continuousAt.mpr (fun t => (frameContinuous (h _ (nz t)) 1).comp newTime_continuous.continuousAt)
  have o0 (g : ℝ → ℂ) : O g 0=crossingFrame g δ (-2*δ) := by simp [O,crossingOldTime]
  have o1 (g : ℝ → ℂ) : O g 1=crossingFrame g δ (2*δ) := by norm_num [O,crossingOldTime]
  have n0 (g : ℝ → ℂ) : N g 0=crossingFrame g 1 (-1) := by simp [N,crossingNewTime]
  have n1 (g : ℝ → ℂ) : N g 1=crossingFrame g 1 2 := by norm_num [N,crossingNewTime]
  let p := crossingRangePath (O u) (cold _ (fun t => su _ (near _ (oz t)).1.1)) (o0 u) (o1 u)
  let q := crossingRangePath (O v) (cold _ (fun t => sv _ (near _ (oz t)).1.2)) (o0 v) (o1 v)
  let a := crossingRangePath (N R.first) (cnew _ R.first_smooth)
    ((n0 _).trans (crossingFrame_left R.first_left ((su _ (near _ lo).1.1).differentiableAt (by simp))))
    ((n1 _).trans (crossingFrame_right R.first_right ((sv _ (near _ hi).1.2).differentiableAt (by simp))))
  let b := crossingRangePath (N R.second) (cnew _ R.second_smooth)
    ((n0 _).trans (crossingFrame_left R.second_left ((sv _ (near _ lo).1.2).differentiableAt (by simp))))
    ((n1 _).trans (crossingFrame_right R.second_right ((su _ (near _ hi).1.1).differentiableAt (by simp))))
  refine ⟨⟨R,p,q,a,b,fun _=>rfl,fun _=>rfl,fun _=>rfl,fun _=>rfl,?_,?_,?_,?_⟩,small.trans_le (min_le_left _ _)⟩
  · rintro _ ⟨t,rfl⟩; exact ⟨(near _ (oz t)).2.1.1,mulmem (near _ (oz t)).2.2.1⟩
  · rintro _ ⟨t,rfl⟩; exact ⟨(near _ (oz t)).2.1.2,mulmem (near _ (oz t)).2.2.2⟩
  · rintro _ ⟨t,rfl⟩; refine ⟨R.first_neighborhood _ (nz t),?_⟩
    change ((1:ℝ):ℂ)*deriv R.first (crossingNewTime t)∈C
    simpa using R.first_cone _ (nz t)
  · rintro _ ⟨t,rfl⟩; refine ⟨R.second_neighborhood _ (nz t),?_⟩
    change ((1:ℝ):ℂ)*deriv R.second (crossingNewTime t)∈C
    simpa using R.second_cone _ (nz t)

end TwoAxisHelicoid.Paper
