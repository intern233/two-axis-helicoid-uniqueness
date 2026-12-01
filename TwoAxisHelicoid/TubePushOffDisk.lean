import TwoAxisHelicoid.TubePushOffDistance

/-!
The normal push-off of a smooth disk on the surface.

Let `φ` be a smooth map of the plane carrying the closed unit disk into the
surface inside the open ball `B(x₀,R)`, with a smooth unit normal field `n`
along it, injective and immersed along the unit circle, and pointing into a
union `Ω` of components of `B \ Σ` at the centre. For small `ℓ`, the push-off
`φ + 3ℓ n` of the whole closed disk lies in `Ω`, at distance exactly `3ℓ`
from the surface (`tube_pushoff_compact`) and at distance at least `2ℓ` from
the sphere; along the circle it is injective (uniqueness of the base point
within the push-off distance) and immersed (compactness of the circle).
Membership in `Ω` follows because the push-offs `φ z + s n z` with
`0 < s < r` form a connected set off the surface inside the ball, meeting
`Ω`, which is relatively clopen.

Reuses `tube_pushoff_compact` (TubePushOffDistance), `tube_surface_isEmbedding`
and `tube_surface_isClosed` (TubeNearestPoint).
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Filter Topology Function Metric Complex
open scoped Topology ContDiff RealInnerProductSpace

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] {Y : M → Fin 3 → ℝ}

set_option maxHeartbeats 1000000 in
/-- The push-off of a smooth disk on the surface by `3ℓ`, for small `ℓ`: it
lies in `Ω` at distance `3ℓ` from the surface and `2ℓ` from the sphere, and
is injective and immersed along the circle. -/
theorem tube_pushoff_disk (embedded : IsClosedEmbedding Y)
    (regular : ∀ q,RegularImmersionChart Y (chartAt ℂ q)) {x₀ : 𝔼} {R : ℝ}
    {Ω : Set 𝔼} (hΩ : IsOpen Ω)
    (clopen : IsOpen ((ball x₀ R \ range (coordinateToEuclidean ∘ Y)) \ Ω))
    {φ n : ℂ → 𝔼} (smoothφ : ContDiff ℝ ∞ φ) (smoothn : ContDiff ℝ ∞ n)
    (surface : ∀ z∈closedBall (0:ℂ) 1,∃ m : M,φ z=coordinateToEuclidean (Y m) ∧
      TubeUnitNormalAt Y m (n z))
    (inside : ∀ z∈closedBall (0:ℂ) 1,φ z∈ball x₀ R)
    (injective : InjOn φ (sphere (0:ℂ) 1))
    (immersed : ∀ w∈sphere (0:ℂ) 1,fderiv ℝ φ w (w*I)≠0)
    (side : ∀ᶠ s in 𝓝[>] (0:ℝ),φ 0+s•n 0∈Ω) :
    ∃ ℓ₀>0,∀ ℓ,0<ℓ → ℓ<ℓ₀ →
      (∀ z∈closedBall (0:ℂ) 1,φ z+(3*ℓ)•n z∈Ω ∧
        infDist (φ z+(3*ℓ)•n z) (range (coordinateToEuclidean ∘ Y))=3*ℓ ∧
        2*ℓ ≤ R-‖φ z+(3*ℓ)•n z-x₀‖) ∧
      InjOn (fun z => φ z+(3*ℓ)•n z) (sphere (0:ℂ) 1) ∧
      ∀ w∈sphere (0:ℂ) 1,fderiv ℝ (fun z => φ z+(3*ℓ)•n z) w (w*I)≠0 := by
  -- the compact image of the disk and its base points
  have Xclosed : IsClosedEmbedding (coordinateToEuclidean ∘ Y) :=
    ⟨tube_surface_isEmbedding embedded,tube_surface_isClosed embedded⟩
  have Ccompact : IsCompact (φ '' closedBall (0:ℂ) 1) :=
    (isCompact_closedBall (0:ℂ) 1).image smoothφ.continuous
  obtain ⟨r,rpos,push⟩ := tube_pushoff_compact embedded regular
    (Xclosed.isCompact_preimage Ccompact)
  have base : ∀ z∈closedBall (0:ℂ) 1,∀ s : ℝ,|s|<r →
      infDist (φ z+s•n z) (range (coordinateToEuclidean ∘ Y))=|s| := by
    intro z hz s hs
    obtain ⟨m,hm,hn⟩ := surface z hz
    have mK : m∈(coordinateToEuclidean ∘ Y) ⁻¹' (φ '' closedBall (0:ℂ) 1) := ⟨z,hz,hm⟩
    rw [hm]
    exact (push m mK (n z) hn s hs).1
  -- the disk lies strictly inside a smaller ball
  obtain ⟨R',hR'R,hR'⟩ := exists_lt_subset_ball Ccompact.isClosed
    (by rintro _ ⟨z,hz,rfl⟩; exact inside z hz)
  -- the push-offs of the whole disk lie in `Ω`
  obtain ⟨r₂,hr₂⟩ : ∃ r₂,r₂=min r (R-R') := ⟨_,rfl⟩
  have r₂pos : 0<r₂ := by rw [hr₂]; exact lt_min rpos (sub_pos.mpr hR'R)
  have r₂r : r₂≤r := by rw [hr₂]; exact min_le_left _ _
  have r₂R : r₂≤R-R' := by rw [hr₂]; exact min_le_right _ _
  have sideAll : ∀ z∈closedBall (0:ℂ) 1,∀ s∈Ioo (0:ℝ) r₂,φ z+s•n z∈Ω := by
    let F : ℂ × ℝ → 𝔼 := fun q => φ q.1+q.2•n q.1
    have Fcont : Continuous F := (smoothφ.continuous.comp continuous_fst).add
      (continuous_snd.smul (smoothn.continuous.comp continuous_fst))
    have pre : IsPreconnected (F '' (closedBall (0:ℂ) 1 ×ˢ Ioo (0:ℝ) r₂)) :=
      ((convex_closedBall (0:ℂ) 1).isPreconnected.prod isPreconnected_Ioo).image F
        Fcont.continuousOn
    have cover : F '' (closedBall (0:ℂ) 1 ×ˢ Ioo (0:ℝ) r₂)⊆
        Ω∪((ball x₀ R \ range (coordinateToEuclidean ∘ Y)) \ Ω) := by
      rintro _ ⟨⟨z,s⟩,⟨hz,hs⟩,rfl⟩
      have hsr : |s|<r := by rw [abs_of_pos hs.1]; exact hs.2.trans_le r₂r
      have hdist := base z hz s hsr
      have notS : F (z,s)∉range (coordinateToEuclidean ∘ Y) := by
        intro hmem
        have h2 : infDist (φ z+s•n z) (range (coordinateToEuclidean ∘ Y))=0 :=
          infDist_zero_of_mem hmem
        rw [hdist,abs_of_pos hs.1] at h2
        exact hs.1.ne' h2
      have inBall : F (z,s)∈ball x₀ R := by
        obtain ⟨m,_,un,_⟩ := surface z hz
        have hzR' : dist (φ z) x₀<R' := hR' ⟨z,hz,rfl⟩
        have e : ‖s•n z‖=s := by rw [norm_smul,un,mul_one,Real.norm_eq_abs,abs_of_pos hs.1]
        have tri := norm_add_le (φ z-x₀) (s•n z)
        rw [← add_sub_right_comm,e,← dist_eq_norm,← dist_eq_norm] at tri
        have hs2 := hs.2
        show dist (φ z+s•n z) x₀<R
        linarith
      by_cases h : F (z,s)∈Ω
      · exact Or.inl h
      · exact Or.inr ⟨⟨inBall,notS⟩,h⟩
    obtain ⟨s₀,hs₀,hs₀'⟩ := (side.and (Ioo_mem_nhdsGT r₂pos)).exists
    have nonempty : (F '' (closedBall (0:ℂ) 1 ×ˢ Ioo (0:ℝ) r₂)∩Ω).Nonempty :=
      ⟨F (0,s₀),⟨(0,s₀),⟨by simp,hs₀'⟩,rfl⟩,hs₀⟩
    have all := pre.subset_left_of_subset_union hΩ clopen disjoint_sdiff_right cover nonempty
    intro z hz s hs
    exact all ⟨(z,s),⟨hz,hs⟩,rfl⟩
  -- immersion along the circle for small `ℓ`
  let G : ℝ × ℂ → 𝔼 := fun q => fderiv ℝ φ q.2 (q.2*I)+(3*q.1)•fderiv ℝ n q.2 (q.2*I)
  have Gcont : Continuous G := by
    have c1 : Continuous fun w : ℂ => fderiv ℝ φ w (w*I) :=
      (smoothφ.continuous_fderiv (by simp)).clm_apply (continuous_id.mul continuous_const)
    have c2 : Continuous fun w : ℂ => fderiv ℝ n w (w*I) :=
      (smoothn.continuous_fderiv (by simp)).clm_apply (continuous_id.mul continuous_const)
    exact (c1.comp continuous_snd).add
      ((continuous_const.mul continuous_fst).smul (c2.comp continuous_snd))
  have immersedNear : ∀ᶠ ℓ in 𝓝 (0:ℝ),∀ w∈sphere (0:ℂ) 1,G (ℓ,w)≠0 := by
    apply (isCompact_sphere (0:ℂ) 1).eventually_forall_of_forall_eventually
      (P := fun ℓ w => G (ℓ,w)≠0)
    intro w hw
    have h0 : G (0,w)≠0 := by
      simp only [G,mul_zero,zero_smul,add_zero]
      exact immersed w hw
    exact Gcont.continuousAt.eventually_ne h0
  obtain ⟨ρ,ρpos,hρ⟩ := Metric.eventually_nhds_iff.mp immersedNear
  refine ⟨min (r₂/3) (min ((R-R')/5) ρ),lt_min (by linarith) (lt_min (by linarith) ρpos),?_⟩
  intro ℓ hℓ hℓ₀
  have l1 : ℓ<r₂/3 := hℓ₀.trans_le (min_le_left _ _)
  have l2 : ℓ<(R-R')/5 := hℓ₀.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have l3 : ℓ<ρ := hℓ₀.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have pos3 : 0<3*ℓ := by linarith
  have h3 : |3*ℓ|<r := by rw [abs_of_pos pos3]; linarith
  refine ⟨fun z hz => ⟨sideAll z hz (3*ℓ) ⟨pos3,by linarith⟩,?_,?_⟩,?_,?_⟩
  · rw [base z hz (3*ℓ) h3,abs_of_pos pos3]
  · obtain ⟨m,_,un,_⟩ := surface z hz
    have hzR' : ‖φ z-x₀‖<R' := by rw [← dist_eq_norm]; exact hR' ⟨z,hz,rfl⟩
    have e : ‖(3*ℓ)•n z‖=3*ℓ := by
      rw [norm_smul,un,mul_one,Real.norm_eq_abs,abs_of_pos pos3]
    have tri := norm_add_le (φ z-x₀) ((3*ℓ)•n z)
    rw [← add_sub_right_comm,e] at tri
    linarith
  · intro z hz w hw heq
    have hz' : z∈closedBall (0:ℂ) 1 := sphere_subset_closedBall hz
    have hw' : w∈closedBall (0:ℂ) 1 := sphere_subset_closedBall hw
    obtain ⟨mz,hmz,hnz⟩ := surface z hz'
    obtain ⟨mw,hmw,hnw⟩ := surface w hw'
    have mzK : mz∈(coordinateToEuclidean ∘ Y) ⁻¹' (φ '' closedBall (0:ℂ) 1) :=
      ⟨z,hz',hmz⟩
    have uniq := (push mz mzK (n z) hnz (3*ℓ) h3).2 mw
    have heq' : φ z+(3*ℓ)•n z=φ w+(3*ℓ)•n w := heq
    have dw : dist (coordinateToEuclidean (Y mz)+(3*ℓ)•n z) (coordinateToEuclidean (Y mw))=
        |3*ℓ| := by
      rw [← hmz,heq',← hmw,dist_eq_norm,add_sub_cancel_left,norm_smul,hnw.1,mul_one,
        Real.norm_eq_abs]
    have same := uniq dw.le
    apply injective hz hw
    rw [hmz,hmw,same]
  · intro w hw
    have hfd : fderiv ℝ (fun z => φ z+(3*ℓ)•n z) w=fderiv ℝ φ w+(3*ℓ)•fderiv ℝ n w := by
      rw [fderiv_fun_add (smoothφ.differentiable (by simp) w)
          ((smoothn.differentiable (by simp) w).fun_const_smul (3*ℓ)),
        fderiv_fun_const_smul (smoothn.differentiable (by simp) w)]
    rw [hfd]
    have := hρ (show dist ℓ 0<ρ by rw [Real.dist_eq,sub_zero,abs_of_pos hℓ]; exact l3) w hw
    simpa only [G,_root_.add_apply,_root_.smul_apply] using this

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.tube_pushoff_disk
