import TwoAxisHelicoid.TransverseTwoFamilyPersistence
import TwoAxisHelicoid.MinimalContactSheet
import TwoAxisHelicoid.ContactProjectionMinor

namespace TwoAxisHelicoid
open Complex Set Filter Topology InnerProductSpace
open scoped Topology ContDiff

/-- Interior first contact for two independent families of actual
minimal sheets. Tangency and one-sided graph ordering are consequences
of the stated frequent separation. -/
theorem two_minimal_families_first_contact {F G : ℝ × ℂ → Fin 3 → ℝ}
    {t : ℝ} {a b : ℂ} (meet : F (t,a)=G (t,b))
    (fa : AnalyticAt ℝ F (t,a)) (gb : AnalyticAt ℝ G (t,b))
    (ha : ∀ᶠ z in 𝓝 a, (∀ j, HarmonicAt (fun u => F (t,u) j) z) ∧ ConformalCoordinateDerivatives (fun u => F (t,u)) z)
    (hb : ∀ᶠ z in 𝓝 b, (∀ j, HarmonicAt (fun u => G (t,u) j) z) ∧ ConformalCoordinateDerivatives (fun u => G (t,u)) z)
    (ia : Function.Injective (fderiv ℝ (fun u => F (t,u)) a))
    (ib : Function.Injective (fderiv ℝ (fun u => G (t,u)) b))
    {U V : Set ℂ} (un : U∈𝓝 a) (vn : V∈𝓝 b)
    (sep : ∃ᶠ s in 𝓝 t, ∀ u∈U, ∀ v∈V, F (s,u)≠G (s,v)) :
    ∀ᶠ u in 𝓝 a, F (t,u)∈(fun v => G (t,v)) '' V := by
  have tangent := two_family_tangent_planes_at_first_contact meet fa.contDiffAt gb.contDiffAt
    ia ib (by simp) un vn sep
  obtain ⟨σ,ma,mb⟩ := common_coordinate_minor_of_tangent_eq _ _ ia ib tangent
  let T : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) := ContinuousLinearMap.pi (fun j => ContinuousLinearMap.proj (σ j))
  have injT : Function.Injective T := by
    intro p q equal
    funext j
    obtain ⟨i,rfl⟩ := σ.surjective j
    exact congrFun equal i
  let A := T ∘ F
  let B := T ∘ G
  have reindex (K : ℝ × ℂ → Fin 3 → ℝ) {z : ℂ}
      (hz : (∀ j, HarmonicAt (fun u => K (t,u) j) z) ∧ ConformalCoordinateDerivatives (fun u => K (t,u)) z) :
      (∀ j, HarmonicAt (fun u => T (K (t,u)) j) z) ∧ ConformalCoordinateDerivatives (fun u => T (K (t,u))) z :=
    ⟨fun j => hz.1 (σ j),conformal_reindex_coordinates σ hz.2⟩
  have derivative (K : ℝ × ℂ → Fin 3 → ℝ) {z : ℂ} (hz : AnalyticAt ℝ K (t,z)) :
      fderiv ℝ (fun u => T (K (t,u))) z=T.comp (fderiv ℝ (fun u => K (t,u)) z) :=
    (T.hasFDerivAt.comp z (hz.comp (analyticAt_const.prod analyticAt_id)).differentiableAt.hasFDerivAt).fderiv
  have aa : AnalyticAt ℝ A (t,a) := (T.analyticAt _).comp fa
  have bb : AnalyticAt ℝ B (t,b) := (T.analyticAt _).comp gb
  have det (K : ℝ × ℂ → Fin 3 → ℝ) {z : ℂ} (kz : AnalyticAt ℝ K (t,z))
      (d : fderiv ℝ (fun u => K (t,u)) z 1 (σ 0)*fderiv ℝ (fun u => K (t,u)) z I (σ 1)-
        fderiv ℝ (fun u => K (t,u)) z 1 (σ 1)*fderiv ℝ (fun u => K (t,u)) z I (σ 0)≠0) :
      fderiv ℝ (fun u => T (K (t,u))) z 1 0*fderiv ℝ (fun u => T (K (t,u))) z I 1-
        fderiv ℝ (fun u => T (K (t,u))) z 1 1*fderiv ℝ (fun u => T (K (t,u))) z I 0≠0 := by
    rw [derivative K kz]
    exact d
  obtain ⟨C⟩ := exists_analytic_contact_sheet aa (spatialGraphProjection_injective _ _ _ (det F fa ma))
  obtain ⟨D⟩ := exists_analytic_contact_sheet bb (spatialGraphProjection_injective _ _ _ (det G gb mb))
  have minor : horizontalMinor (planePartial 1 (fun u => B (t,u)) b) (planePartial I (fun u => B (t,u)) b)≠0 := by
    simpa only [B,Function.comp_apply,horizontalMinor,planePartial,mul_comm] using det G gb mb
  have regular : Function.Injective (fderiv ℝ (fun u => A (t,u)) a) := derivative F fa ▸ injT.comp ia
  have coincident := minimal_contact_sheet_germs_coincide aa bb (congrArg T meet)
    (ha.mono fun _ h => reindex F h) (hb.mono fun _ h => reindex G h) regular C D minor un vn
    (sep.mono fun s hs u hu v hv equal => hs u hu v hv (injT equal))
  filter_upwards [coincident] with u point
  obtain ⟨v,hv,equal⟩ := point
  exact ⟨v,hv,injT equal⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.two_minimal_families_first_contact
