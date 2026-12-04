import TwoAxisHelicoid.PaperAssociateRemainderVelocity
import TwoAxisHelicoid.WeierstrassLogGauss

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Function Topology
open scoped Topology

def associateHeightTrack (w : ℂ) (a t : ℝ) : ℂ := w+t • (a⁻¹ • I)

def associateHorizontalProjection (a k : ℝ) : (Fin 3→ℝ) →L[ℝ] (ℝ×ℝ) :=
  ((-a*(1+k^2)) • (ContinuousLinearMap.proj 0 : (Fin 3→ℝ) →L[ℝ] ℝ)).prod
  ((-a*(1+k^2)) • (ContinuousLinearMap.proj 1 : (Fin 3→ℝ) →L[ℝ] ℝ))

theorem associateHeightTrack_deriv (w : ℂ) (a t : ℝ) :
    HasDerivAt (associateHeightTrack w a) (a⁻¹ • I) t := by
  change HasDerivAt (fun u : ℝ => w+u • (a⁻¹ • I)) (a⁻¹ • I) t
  simpa only [id_eq,one_smul] using ((hasDerivAt_id t).smul_const (a⁻¹ • I)).const_add w

/-- The projected level velocity is derived from the full derivative
of the original immersion in its physical height coordinate. -/
theorem actual_associate_height_track_velocity (w L : ℂ) {a : ℝ} (an : a≠0) (k t : ℝ)
    {X : ℂ→Fin 3→ℝ} (dx : HasFDerivAt X
      (nullRealDerivative (weierstrassTriple (exp L) 1)) (associateHeightTrack w a t)) :
    HasDerivAt (fun u : ℝ => associateHorizontalProjection a k (X (associateHeightTrack w a u)))
      (associateLogVelocity k L) t := by
  let D := nullRealDerivative (weierstrassTriple (exp L) 1)
  let J := associateHorizontalProjection a k
  have meas := (J.hasFDerivAt.comp _ dx).comp_hasDerivAt t (associateHeightTrack_deriv w a t)
  apply meas.congr_deriv
  change J (D (a⁻¹ • I)) = _
  rw [map_smul,show D I=logGaussTangentY L.re L.im from (weierstrass_exp_real_tangents L).2]
  apply Prod.ext
  · change (-a*(1+k^2))*(a⁻¹*(Real.cosh L.re*Real.sin L.im))= _
    dsimp [associateLogVelocity]
    field_simp [an]
  · change (-a*(1+k^2))*(a⁻¹*(-Real.cosh L.re*Real.cos L.im))= _
    dsimp [associateLogVelocity]
    field_simp [an]

theorem associate_physical_track_injective {X : ℂ→Fin 3→ℝ} {w : ℂ} {a k : ℝ} (an : a≠0)
    {K : Set ℝ} {U : Set ℂ} (maps : MapsTo (associateHeightTrack w a) K U)
    (inj : InjOn X U) (height : ∀ z∈U,X z 2=z.re) :
    InjOn (fun t : ℝ => associateHorizontalProjection a k (X (associateHeightTrack w a t))) K := by
  have nz : -a*(1+k^2)≠0 := mul_ne_zero (neg_ne_zero.mpr an) (by positivity)
  intro s hs t ht proj
  have h0 := mul_left_cancel₀ nz (congrArg Prod.fst proj)
  have h1 := mul_left_cancel₀ nz (congrArg Prod.snd proj)
  have h2 := calc
    X (associateHeightTrack w a s) 2 = w.re := by rw [height _ (maps hs)]; simp [associateHeightTrack]
    _ = X (associateHeightTrack w a t) 2 := by rw [height _ (maps ht)]; simp [associateHeightTrack]
  have eq := inj (maps hs) (maps ht) (show X (associateHeightTrack w a s)=X (associateHeightTrack w a t) by
    funext j; fin_cases j
    · exact h0
    · exact h1
    · exact h2)
  have im := congrArg Complex.im eq
  simp [associateHeightTrack] at im
  exact im.resolve_right an

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.actual_associate_height_track_velocity
#print axioms TwoAxisHelicoid.Paper.associate_physical_track_injective
