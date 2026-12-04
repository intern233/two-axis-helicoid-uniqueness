import TwoAxisHelicoid.PaperCenteredEndDisks
import Mathlib.Topology.MetricSpace.Sequences

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Metric Filter Topology
open scoped ContDiff Manifold RealInnerProductSpace

private theorem window_positive_dilation_distance (a : ℝ) (ha : 0<a)
    (x c : E3) : dist (a • x) c=a*dist x (a⁻¹ • c) := by
  calc dist (a • x) c=‖a • (x-a⁻¹ • c)‖ := by
         rw [dist_eq_norm,smul_sub,smul_smul,mul_inv_cancel₀ ha.ne',one_smul]
       _=a*dist x (a⁻¹ • c) := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos ha,dist_eq_norm]

/-- Every prescribed positive interval of radii outside the shrinking core
contains a regular cutting radius for the scaled surface, simultaneously
giving genuine closed disks for all its ball components. -/
theorem paper_dilated_transverse_disk_cuts_in_every_window (s : PaperSurface) :
    let X := coordinateToEuclidean ∘ s.position
    ∃ B : ℝ, 0<B ∧ ∀ a : ℝ, 0<a → ∀ c : E3, ∀ r b : ℝ,0<r → r<b →
      a*B+b≤‖c‖ → ∃ ρ∈Ioo r b,
        (∀ q:s.carrier,dist (a • X q) c=ρ → ∃ p:s.carrier,q∈(chartAt ℂ p).source ∧ ∃ v:ℂ,
          inner ℝ (coordinateToEuclidean (fderiv ℝ ((fun z=>a • s.position z) ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) q) v))
            (c-a • X q)≠0) ∧
        ∀ p : s.carrier, a • X p∈ball c ρ →
          let V := connectedComponentIn ((fun q => a • X q) ⁻¹' ball c ρ) p
          (∀ q∈frontier V, a • X q∈sphere c ρ) ∧
          ∃ D : closedBall (0:ℂ) 1 ≃ₜ closure V,
            ∀ z, z.1∈ball (0:ℂ) 1 ↔ (D z).1∈V := by
  intro X
  let : SecondCountableTopology s.carrier := s.closedEmbedding.isEmbedding.secondCountableTopology
  obtain ⟨B,Bp,cuts⟩ := paper_transverse_ball_closed_disks_outside_fixed_core s
    (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ))
  refine ⟨B,Bp,?_⟩
  intro a ap c r b rp rb far
  obtain ⟨R,bounds,transverse⟩ := minimal_surface_exists_regular_radius s.regular_charts s.minimal
    (a⁻¹ • c) (div_nonneg rp.le ap.le) ((div_lt_div_iff_of_pos_right ap).mpr rb : r/a<b/a)
  have Rp : 0<R := (div_pos rp ap).trans bounds.1
  have nearCore : B+R≤‖a⁻¹ • c‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.2 ap),inv_mul_eq_div]
    apply (le_div_iff₀ ap).mpr
    have upper := (lt_div_iff₀ ap).mp bounds.2
    nlinarith
  refine ⟨a*R,⟨?_,?_⟩,?_,?_⟩
  · have h := (div_lt_iff₀ ap).mp bounds.1
    nlinarith
  · have h := (lt_div_iff₀ ap).mp bounds.2
    nlinarith
  · intro q onSphere
    rw [window_positive_dilation_distance a ap,mul_right_inj' ap.ne'] at onSphere
    obtain ⟨p,pin,v,ne⟩:=transverse q onSphere
    refine ⟨p,pin,v,?_⟩
    let L: (Fin 3→ℝ)≃L[ℝ](Fin 3→ℝ):=(LinearEquiv.smulOfNeZero ℝ (Fin 3→ℝ) a ap.ne').toContinuousLinearEquiv
    let e:=chartAt ℂ p
    let Z:=s.position ∘ e.symm
    have deriv:fderiv ℝ ((fun z=>a • s.position z) ∘ e.symm) (e q)=L.toContinuousLinearMap.comp (fderiv ℝ Z (e q)):=L.comp_fderiv
    have yy:c-a • X q=a • (a⁻¹ • c-X q):=by rw [smul_sub,smul_smul,mul_inv_cancel₀ ap.ne',one_smul]
    change inner ℝ (coordinateToEuclidean (fderiv ℝ ((fun z=>a • s.position z) ∘ e.symm) (e q) v)) (c-a • X q)≠0
    rw [deriv]
    change inner ℝ (coordinateToEuclidean (a • fderiv ℝ Z (e q) v)) (c-a • X q)≠0
    rw [map_smul,yy,real_inner_smul_left,real_inner_smul_right]
    exact mul_ne_zero ap.ne' (mul_ne_zero ap.ne' ne)
  intro p pin V
  have sets : ((fun q => a • X q) ⁻¹' ball c (a*R))=X ⁻¹' ball (a⁻¹ • c) R := by
    ext q
    simp only [mem_preimage,mem_ball,window_positive_dilation_distance a ap,mul_lt_mul_iff_right₀ ap]
  have inside : X p∈ball (a⁻¹ • c) R := by
    simpa only [mem_ball,window_positive_dilation_distance a ap,mul_lt_mul_iff_right₀ ap] using pin
  obtain ⟨edge,D,interior⟩ := cuts R Rp (a⁻¹ • c) nearCore transverse p inside
  have equal : V=connectedComponentIn (X ⁻¹' ball (a⁻¹ • c) R) p := by dsimp [V]; rw [sets]
  refine ⟨?_,?_⟩
  · intro q hq
    rw [mem_sphere,window_positive_dilation_distance a ap]
    have eq := mem_sphere.mp (edge q (equal ▸ hq))
    change dist (X q) (a⁻¹ • c)=R at eq
    rw [eq]
  · let D' : closedBall (0:ℂ) 1 ≃ₜ closure V :=
      D.trans (Homeomorph.setCongr (congrArg closure equal.symm))
    refine ⟨D',fun z => ?_⟩
    change z.1∈ball (0:ℂ) 1 ↔ (D z).1∈V
    rw [equal]
    exact interior z

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_dilated_transverse_disk_cuts_in_every_window
