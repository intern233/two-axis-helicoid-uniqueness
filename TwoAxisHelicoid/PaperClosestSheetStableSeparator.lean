import TwoAxisHelicoid.PaperCompactDiskNormalFoot
import TwoAxisHelicoid.TubeTIUnconditional
import TwoAxisHelicoid.LoopLinkingPushOff
import Mathlib.Tactic
namespace TwoAxisHelicoid.Paper
open Complex Set Metric Filter Function Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff
local notation "E3" => EuclideanSpace ℝ (Fin 3)
noncomputable section
variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] {Y : M → Fin 3 → ℝ}

/-- The immersed stable barrier disk truly passes through the short connector.
It lies in the complement of the entire original surface and has the actual
pushed-out loop as trace, with an explicit boundary-radius loss. -/
theorem immersed_separator_disk_of_nearest_normal (emb : IsClosedEmbedding Y)
    (reg : ∀ p,RegularImmersionChart Y (chartAt ℂ p))
    (minim : ∀ p,coordinateMeanCurvature (Y ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) p)=0)
    {c : E3} {R B tol : ℝ} (Rp : 0<R) (tp : 0<tol)
    (tr : ∀ q : M,dist (coordinateToEuclidean (Y q)) c=R → ∃ p : M,
      q∈(chartAt ℂ p).source ∧ ∃ v : ℂ, ⟪coordinateToEuclidean
        (fderiv ℝ (Y ∘ (chartAt ℂ p).symm) (chartAt ℂ p q) v),c-coordinateToEuclidean (Y q)⟫≠0)
    {φ N : ℂ → E3} (dφ : ContDiff ℝ ∞ φ) (dN : ContDiff ℝ ∞ N)
    (inj : InjOn φ (closedBall 0 1)) (rank : ∀ z∈closedBall (0:ℂ) 1,Injective (fderiv ℝ φ z))
    (tang : ∀ z∈closedBall (0:ℂ) 1,∀ v,⟪N z,fderiv ℝ φ z v⟫=0)
    (surf : ∀ z∈closedBall (0:ℂ) 1,∃ p : M, φ z=coordinateToEuclidean (Y p) ∧ TubeUnitNormalAt Y p (N z))
    (inside : MapsTo φ (closedBall 0 1) (ball c R))
    (far : ∀ z∈sphere (0:ℂ) 1,B≤dist (φ z) c)
    {z₀ : ℂ} (central : z₀∈ball (0:ℂ) 1) {y : E3} (different : y≠φ z₀)
    (nearest : ∀ u∈closedBall (0:ℂ) 1,dist y (φ z₀)≤dist y (φ u))
    (direction : y=φ z₀+dist y (φ z₀) • N z₀)
    (μ : Path y (φ z₀)) (onSurface : ∀ t, μ t∈range (coordinateToEuclidean ∘ Y)) :
    let X := coordinateToEuclidean ∘ Y
    let Ω := ball c R \ range X
    ∃ ℓ : ℝ, 0<ℓ ∧ 3*ℓ<tol ∧
      ∃ h : IsTubeRegionBarrier (range X) Ω c R (6*ℓ) (tubeBarrier Ω (range X) c R (3*ℓ)),
        ∃ γ : freeLoop h.positive, IsSmoothEmbeddedLoop (E := E3) γ ∧
        (∀ θ, B-tol < dist (γ θ : E3) c) ∧
        ∃ (q : C(closedDisk,h.positive)) (Q : ℂ → h.positive),
          IsMorreyDisk (canonicalPositiveDomainMetric (euclideanMetric (E := E3)) h.smooth
            h.positive h.mem_positive) γ q ∧
          ∃ _ : SmoothDiskExtension (E := E3) q Q,
            (∀ z∈closedBall (0:ℂ) 1,tubeBarrier Ω (range X) c R (3*ℓ) (Q z)=1) ∧
            (∀ z∈ball (0:ℂ) 1,HarmonicAt (fun w => (Q w : E3)) z) ∧
            (∀ z∈closedBall (0:ℂ) 1,(Q z : E3)∈Ω) ∧
            (barrierRegularLocus Q : Set ℂ)=ball (0:ℂ) 1 ∧
            ∃ z : closedDisk,(q z : E3)∈segment ℝ (φ z₀) y := by
  classical
  let X := coordinateToEuclidean ∘ Y
  let Ω := ball c R \ range X
  have openΩ : IsOpen Ω := isOpen_ball.sdiff (tube_surface_isClosed emb)
  have unit : ∀ z∈closedBall (0:ℂ) 1, ‖N z‖=1 := by
    intro z hz
    obtain ⟨m,_,hn⟩ := surf z hz
    exact hn.1
  obtain ⟨ρ,ρp,foot⟩ := compact_disk_uniform_normal_foot emb reg dφ.continuous inj surf
  have hz0 : (0:ℂ)∈closedBall 0 1 := by simp
  have centerinside : ∀ᶠ t : ℝ in 𝓝 0, φ 0+t • N 0∈ball c R :=
    ((continuous_const.add (continuous_id.smul continuous_const)).tendsto (0:ℝ)).eventually
      (isOpen_ball.mem_nhds (by simpa using inside hz0))
  have hside : ∀ᶠ t : ℝ in 𝓝[>] 0,φ 0+t • N 0∈Ω := by
    filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds ρp).filter_mono nhdsWithin_le_nhds,
      centerinside.filter_mono nhdsWithin_le_nhds] with t htp htr inball
    exact ⟨inball,(foot t htp htr 0 hz0).1⟩
  have immersed : ∀ w∈sphere (0:ℂ) 1,fderiv ℝ φ w (w*I)≠0 := by
    intro w hw he
    have hw0 : w ≠ 0 := by rintro rfl; simp at hw
    exact (mul_ne_zero hw0 I_ne_zero) ((rank w (sphere_subset_closedBall hw)) (he.trans (map_zero _).symm))
  obtain ⟨ℓ₀,ℓ₀p,stable⟩ := tube_pushoff_stable_disk_immersed emb reg minim Rp tr openΩ
    (Subset.rfl : Ω⊆ball c R \ range X) (by change IsOpen (Ω \ Ω); simp) dφ dN surf inside
    (inj.mono sphere_subset_closedBall) immersed hside
  have hnear : ∀ᶠ z in 𝓝 z₀, ‖N z‖=1 := by
    filter_upwards [isOpen_ball.mem_nhds central] with z hz
    exact unit z (ball_subset_closedBall hz)
  have transv := disk_pushoff_transverse_near_zero (dφ.differentiable (by simp) z₀)
    (dN.differentiable (by simp) z₀) (rank z₀ (ball_subset_closedBall central)) hnear
    (tang z₀ (ball_subset_closedBall central)) direction
  obtain ⟨δ,δp,hδ⟩ := Metric.eventually_nhds_iff.mp transv
  have dp : 0<dist y (φ z₀) := dist_pos.mpr different
  have mp : 0 < min ℓ₀ (min (ρ/3) (min (δ/3) (min (tol/3) (dist y (φ z₀)/3)))) := by positivity
  obtain ⟨ℓ,ℓp,small⟩ := exists_between mp
  simp only [lt_min_iff] at small
  have p3 : 0<3*ℓ := by positivity
  have hρ : 3*ℓ<ρ := by linarith [small.2.1]
  have hδ' : 3*ℓ<δ := by linarith [small.2.2.1]
  have htol : 3*ℓ<tol := by linarith [small.2.2.2.1]
  have hd : 3*ℓ≤dist y (φ z₀) := by linarith [small.2.2.2.2]
  obtain ⟨h,γ,embγ,formula,_,_,_,_,_,q,Q,morrey,ext,core,harm,inΩ,_,_,unbr⟩ := stable ℓ ℓp small.1
  have form (θ : loopCircle) : (γ θ : E3)=φ (orientationRay θ)+(3*ℓ) • N (orientationRay θ) := by
    obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective θ
    rw [show ((t : ℝ) : loopCircle)=((t : ℝ) : OrientationCircle) from rfl,loop_linking_orientationRay_coe]
    exact formula t
  refine ⟨ℓ,ℓp,htol,h,γ,embγ,?_,q,Q,morrey,ext,core,harm,fun z hz => (inΩ z hz).1,unbr,?_⟩
  · intro θ
    have sphereθ : orientationRay θ∈sphere (0:ℂ) 1 := by
      obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective θ
      rw [loop_linking_orientationRay_coe]
      exact circleMap_mem_sphere _ (by norm_num) _
    have len : dist (γ θ : E3) (φ (orientationRay θ))=3*ℓ := by
      simp [form,dist_eq_norm,norm_smul,Real.norm_eq_abs,abs_of_pos ℓp,unit _ (sphere_subset_closedBall sphereθ)]
    have trd := dist_triangle (φ (orientationRay θ)) (γ θ : E3) c
    rw [dist_comm (φ _) (γ θ : E3),len] at trd
    linarith [far _ sphereθ]
  · refine loop_linking_traced_disk_meets_segment morrey.trace
      ((dφ.add (dN.const_smul (3*ℓ))).differentiable (by simp)) form μ ?_ ?_ {z₀} ?_ ?_ ?_ ?_
    · intro z t equal
      have hq : (q z : E3)∈Ω := by rw [←ext.1 z]; exact (inΩ z z.2).1
      exact hq.2 (equal ▸ onSurface t)
    · intro t z hz e
      exact (foot (3*ℓ) p3 hρ z hz).1 (e ▸ onSurface t)
    · simpa using mem_ball_zero_iff.mp central
    · simp
    · intro z hz
      simpa only [Finset.mem_singleton] using (nearest_disk_pushoff_segment_singleton
        (ball_subset_closedBall central) dp p3.le hd direction unit nearest
        (fun z hz => (foot (3*ℓ) p3 hρ z hz).2) z hz)
    · intro z hz
      have e : z=z₀ := Finset.mem_singleton.mp hz
      subst z
      exact hδ (by simpa [Real.dist_eq,abs_of_pos ℓp] using hδ')
end
end TwoAxisHelicoid.Paper
