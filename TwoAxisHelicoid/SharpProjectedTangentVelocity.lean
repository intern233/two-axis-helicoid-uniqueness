import TwoAxisHelicoid.SurfaceProjectedAcceleration

set_option autoImplicit false
namespace TwoAxisHelicoid
open Set Filter Complex Topology
open scoped Topology ContDiff RealInnerProductSpace

/-- Differentiating orthogonal projection onto a moving tangent plane
has operator norm |dN|, rather than the triangle-inequality bound 2|dN|. -/
theorem projectedTangentVelocity_derivative_norm_sharp
    {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u n a:E} (hu:‖u‖=1) (hn:‖n‖=1) (orth:⟪n,a⟫=0) :
    ‖-(⟪u,n⟫ • a+⟪u,a⟫ • n)‖ ≤ ‖a‖ := by
  have proj:‖projectedTangentVelocity u n‖^2=1-⟪u,n⟫^2 := by
    rw [projectedTangentVelocity,norm_sub_sq_real,real_inner_smul_right,
      norm_smul,Real.norm_eq_abs,hn,hu,mul_one,sq_abs]
    ring
  have dot:⟪projectedTangentVelocity u n,a⟫=⟪u,a⟫ := by
    rw [projectedTangentVelocity,inner_sub_left,real_inner_smul_left,orth,mul_zero,sub_zero]
  have cs:⟪u,a⟫^2 ≤ (1-⟪u,n⟫^2)*‖a‖^2 := by
    have h:=(sq_le_sq₀ (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
      (abs_real_inner_le_norm (projectedTangentVelocity u n) a)
    simpa only [sq_abs,dot,mul_pow,proj] using h
  have eq:‖-(⟪u,n⟫ • a+⟪u,a⟫ • n)‖^2=
      ⟪u,n⟫^2*‖a‖^2+⟪u,a⟫^2 := by
    rw [norm_neg,norm_add_sq_real,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
      hn,mul_one,mul_pow,sq_abs,sq_abs,real_inner_smul_left,real_inner_smul_right,
      real_inner_comm n a,orth]
    ring
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by rw [eq];nlinarith [cs])

/-- The sharp derivative bound uses the true local unit-normal
condition, which implies that its derivative is perpendicular to it. -/
theorem projectedTangentVelocity_derivative_sharp
    {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n:ℝ → E} {dn u:E} {t:ℝ} (hd:HasDerivAt n dn t)
    (hu:‖u‖=1) (unit:∀ᶠ s in 𝓝 t,‖n s‖=1) :
    ∃ a:E,HasDerivAt (fun s=>projectedTangentVelocity u (n s)) a t ∧ ‖a‖ ≤ ‖dn‖ := by
  have constant:(fun s=>⟪n s,n s⟫)=ᶠ[𝓝 t] fun _=>1 := by
    filter_upwards [unit] with s hs
    rw [real_inner_self_eq_norm_sq,hs,one_pow]
  have zero:=((hd.inner ℝ hd).congr_of_eventuallyEq constant.symm).unique (hasDerivAt_const t (1:ℝ))
  have orth:⟪n t,dn⟫=0 := by
    rw [real_inner_comm (n t) dn] at zero
    linarith
  let a:= -(⟪u,n t⟫ • dn+⟪u,dn⟫ • n t)
  refine ⟨a,?_,projectedTangentVelocity_derivative_norm_sharp hu unit.self_of_nhds orth⟩
  have hi:HasDerivAt (fun s=>⟪u,n s⟫) ⟪u,dn⟫ t := by
    simpa only [inner_zero_left,add_zero] using (hasDerivAt_const t u).inner ℝ hd
  have hp : HasDerivAt (fun s=>⟪u,n s⟫ • n s)
      (⟪u,n t⟫ • dn+⟪u,dn⟫ • n t) t:=HasDerivAt.smul hi hd
  simpa only [projectedTangentVelocity,a,zero_sub] using
    HasDerivAt.fun_sub (hasDerivAt_const t u) hp

theorem projected_field_directional_derivative_sharp {f n:ℂ → SurfaceEuclideanSpace} {z:ℂ}
    {u:SurfaceEuclideanSpace} (hu:‖u‖=1) (unit:∀ᶠ w in 𝓝 z,‖n w‖=1)
    (hf:DifferentiableAt ℝ f z) (hd:DifferentiableAt ℝ n z)
    (he:f=ᶠ[𝓝 z] fun w=>projectedTangentVelocity u (n w)) (v:ℂ) :
    ‖fderiv ℝ f z v‖ ≤ ‖fderiv ℝ n z v‖ := by
  let l:=fun t:ℝ=>z+t • v
  have hl:HasDerivAt l v 0 := by
    simpa only [l,id_eq,zero_add,one_smul] using
      (hasDerivAt_const (0:ℝ) z).fun_add ((hasDerivAt_id (0:ℝ)).smul_const v)
  have h0:l 0=z:=by simp [l]
  have hf':HasFDerivAt f (fderiv ℝ f z) (l 0):=h0.symm ▸ hf.hasFDerivAt
  have hd':HasFDerivAt n (fderiv ℝ n z) (l 0):=h0.symm ▸ hd.hasFDerivAt
  have tl:Tendsto l (𝓝 0) (𝓝 z):=h0 ▸ hl.continuousAt.tendsto
  obtain ⟨a,ha,hb⟩:=projectedTangentVelocity_derivative_sharp (hd'.comp_hasDerivAt 0 hl)
    hu (tl.eventually unit)
  have hh:f∘l=ᶠ[𝓝 (0:ℝ)] fun t=>projectedTangentVelocity u ((n∘l) t):=tl.eventually he
  have eq:=(hf'.comp_hasDerivAt 0 hl).unique (ha.congr_of_eventuallyEq hh)
  rwa [eq]

/-- A true projected orbit has spatial acceleration at most the
actual Weingarten bound k, with no geodesic-existence premise. -/
theorem projected_surface_orbit_acceleration_sharp {M:Type*} [TopologicalSpace M]
    {F:M → Fin 3 → ℝ} {e:M → OpenPartialHomeomorph M ℂ}
    (he:∀ q,q∈(e q).source) (hr:∀ q,RegularImmersionChart F (e q))
    {K:Set M} {B:ℝ} (hB:0 ≤ B) (hII:HasBoundedSurfaceWeingarten F e K B)
    {u:SurfaceEuclideanSpace} (hu:‖u‖=1) {V:(Fin 3 → ℝ) → Fin 3 → ℝ}
    (hV:ContDiff ℝ 1 V)
    (hproj:∀ q,coordinateToEuclidean (V (F q))=(chartEuclideanTangent F (e q) (e q q)).starProjection u)
    (q:M) (hq:q∉K) :
    ‖coordinateToEuclidean (fderiv ℝ V (F q) (V (F q)))‖ ≤ B := by
  let z:=e q q
  let Y:=F∘(e q).symm
  let G:=coordinateToEuclidean∘V∘Y
  have hy:Y z=F q:=congrArg F ((e q).left_inv (he q))
  have hY:=(hr q z ((e q).map_source (he q))).1.differentiableAt (by simp)
  have hV':HasFDerivAt V (fderiv ℝ V (F q)) (Y z):=
    hy.symm ▸ (hV.differentiable one_ne_zero (F q)).hasFDerivAt
  have hg:HasFDerivAt G (coordinateToEuclidean.comp ((fderiv ℝ V (F q)).comp (fderiv ℝ Y z))) z:=
    coordinateToEuclidean.hasFDerivAt.comp z (hV'.comp z hY.hasFDerivAt)
  obtain ⟨n,hn,hc,hbound⟩:=hII q
  have hG:G=ᶠ[𝓝 z] fun w=>projectedTangentVelocity u (n w) := by
    filter_upwards [surface_projection_chart_germ he hr q u hc] with w hw
    exact (hproj ((e q).symm w)).trans hw
  obtain ⟨a,ha⟩:=projected_field_tangent_chart he hr hproj (hr q) q (he q)
  have h:=projected_field_directional_derivative_sharp hu (hc.mono fun _ h=>h.1)
    hg.differentiableAt hn.differentiableAt_one hG a
  rw [hg.fderiv] at h
  change ‖coordinateToEuclidean (fderiv ℝ V (F q) (fderiv ℝ Y z a))‖ ≤ _ at h
  change fderiv ℝ Y z a=V (F q) at ha
  rw [ha] at h
  have hb:=hbound hq a
  change ‖fderiv ℝ n z a‖ ≤ B*‖coordinateToEuclidean (fderiv ℝ Y z a)‖ at hb
  rw [ha,hproj] at hb
  have speed:=(chartEuclideanTangent F (e q) (e q q)).norm_starProjection_apply_le u
  rw [hu] at speed
  exact h.trans (hb.trans ((mul_le_mul_of_nonneg_left speed hB).trans_eq (mul_one _)))

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.projectedTangentVelocity_derivative_sharp
#print axioms TwoAxisHelicoid.projected_surface_orbit_acceleration_sharp
