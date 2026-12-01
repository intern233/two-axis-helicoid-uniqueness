import TwoAxisHelicoid.GraphContactGermEquation
import TwoAxisHelicoid.AnalyticDriftCriticalZeros
import TwoAxisHelicoid.PhysicalSheetGerms

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Function Topology InnerProductSpace
open scoped Topology ContDiff InnerProductSpace Laplacian

theorem regular_minimal_tangency_contacts_rigid {X Y : ℂ → Fin 3 → ℝ} {a b : ℂ}
    (hx : ∀ᶠ z in 𝓝 a, (∀ j, HarmonicAt (fun u => X u j) z) ∧ ConformalCoordinateDerivatives X z)
    (hy : ∀ᶠ z in 𝓝 b, (∀ j, HarmonicAt (fun u => Y u j) z) ∧ ConformalCoordinateDerivatives Y z)
    (ix : Injective (fderiv ℝ X a)) (meet : X a=Y b)
    (tangent : ∀ v, ∃ w, fderiv ℝ X a v=fderiv ℝ Y b w)
    (minor : fderiv ℝ Y b 1 0*fderiv ℝ Y b I 1-fderiv ℝ Y b 1 1*fderiv ℝ Y b I 0≠0)
    {V₀ V₁ : Set ℂ} (nbd : V₀∈𝓝 b) (v₁nbd : V₁∈𝓝 b)
    (contacts : ∀ᶠ z in 𝓝 a, ∀ y∈V₁, X z=Y y →
      ∀ v:ℂ,∃ w:ℂ,fderiv ℝ X z v=fderiv ℝ Y y w) :
    ∀ᶠ z in 𝓝 a, X z∈Y '' V₀ := by
  let P := spatialGraphProjection 0 1
  let F := fun p : ℝ × ℂ => Y p.2
  let point := P (Y b)
  have ax : AnalyticAt ℝ X a := analyticAt_pi_iff.mpr (fun j => _root_.HarmonicAt.analyticAt (hx.self_of_nhds.1 j))
  have ay : AnalyticAt ℝ Y b := analyticAt_pi_iff.mpr (fun j => _root_.HarmonicAt.analyticAt (hy.self_of_nhds.1 j))
  have af : AnalyticAt ℝ F (0,b) := ay.comp ((ContinuousLinearMap.snd ℝ ℝ ℂ).analyticAt _)
  obtain ⟨G⟩ := exists_analytic_contact_sheet af (spatialGraphProjection_injective _ 0 1 minor)
  let g := fun w : ℂ => G.height (0,w)
  let h := fun w : ℂ => G.inv (0,w)
  have an : AnalyticAt ℝ g point := (G.analytic_height af).comp (analyticAt_const.prod analyticAt_id)
  have pin : P (X a)=point := congrArg P meet
  have ag : AnalyticAt ℝ g (P (X a)) := pin ▸ an
  have mY : horizontalMinor (planePartial 1 Y b) (planePartial I Y b)≠0 := by
    simpa only [horizontalMinor,planePartial,mul_comm (fderiv ℝ Y b I 0) _] using minor
  have pde : ∀ᶠ w in 𝓝 (P (X a)), cartesianMinimalGraphOperator g w=0 := pin ▸ G.minimal_graph af hy mY
  let f := immersionGraphDifference X g
  obtain ⟨A,B,ca,cb,eq⟩ := harmonic_immersion_graph_difference_local_drift hx ix ag pde
  have fixed (w : ℂ) : ContinuousAt (fun w : ℂ => ((0:ℝ),w)) w := continuousAt_const.prodMk continuousAt_id
  have center : h point=b := G.center
  have g0 : g point=Y b 2 := congrArg (fun v => Y v 2) center
  have left : ∀ᶠ y in 𝓝 b, h (P (Y y))=y := (fixed b).eventually G.left_inv
  let V := V₀∩{y | h (P (Y y))=y}
  have vnb : V∈𝓝 b := inter_mem nbd left
  have right : ∀ᶠ w in 𝓝 point, P (Y (h w))=w := (fixed point).eventually G.right_inv
  have invt : Tendsto h (𝓝 point) (𝓝 b) := center ▸ (G.analytic.comp (analyticAt_const.prod analyticAt_id)).continuousAt.tendsto
  have project : Tendsto (P ∘ X) (𝓝 a) (𝓝 point) := pin ▸ (P.continuous.continuousAt.comp ax.continuousAt).tendsto
  let L : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 2-(fderiv ℝ g point).comp P
  have dF (Z : ℂ → Fin 3 → ℝ) (z : ℂ) (az : AnalyticAt ℝ Z z) (pz : P (Z z)=point) :
      HasFDerivAt (immersionGraphDifference Z g) (L.comp (fderiv ℝ Z z)) z := by
    have p := P.hasFDerivAt.comp z az.differentiableAt.hasFDerivAt
    have grad : HasFDerivAt g (fderiv ℝ g point) (P (Z z)) := pz ▸ an.differentiableAt.hasFDerivAt
    exact ((ContinuousLinearMap.proj 2 : (Fin 3 → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp z az.differentiableAt.hasFDerivAt).sub (grad.comp z p)
  have zy : immersionGraphDifference Y g =ᶠ[𝓝 b] 0 := by
    filter_upwards [left] with y hy
    exact sub_eq_zero.mpr (congrArg (fun v => Y v 2) hy.symm)
  have nullY : L.comp (fderiv ℝ Y b)=0 := (dF Y b ay rfl).fderiv.symm.trans (zy.fderiv_eq.trans (by simp))
  have flat : fderiv ℝ f a=0 := by
    rw [show fderiv ℝ f a=_ from (dF X a ax pin).fderiv]
    apply ContinuousLinearMap.ext
    intro v
    obtain ⟨w,e⟩ := tangent v
    change L (fderiv ℝ X a v)=0
    rw [e]
    exact congrArg (fun D : ℂ →L[ℝ] ℝ => D w) nullY
  have touch : f a=0 := sub_eq_zero.mpr ((congrFun meet 2).trans ((congrArg g pin).trans g0).symm)
  have exactSet : ∀ᶠ z in 𝓝 a, f z=0 ↔ X z∈Y '' V := by
    filter_upwards [project.eventually right,project.eventually (invt.eventually vnb)] with z proj vin
    constructor
    · intro hz
      exact ⟨h (P (X z)),vin,eq_of_cartesian_graph_data proj (sub_eq_zero.mp hz).symm⟩
    · rintro ⟨y,hy,eq⟩
      change X z 2-g (P (X z))=0
      rw [← eq]
      exact sub_eq_zero.mpr (congrArg (fun v => Y v 2) hy.2.symm)
  have critical : ∀ᶠ z in 𝓝 a, f z=0 → fderiv ℝ f z=0 := by
    filter_upwards [contacts,ax.eventually_analyticAt,project.eventually an.eventually_analyticAt,
      project.eventually right,project.eventually (invt.eventually v₁nbd),
      project.eventually (invt.eventually ay.eventually_analyticAt),
      project.eventually (invt.eventually (eventually_eventually_nhds.mpr zy))]
      with z tangentZ az agz proj inside ayz zeroY
    intro fz
    let y := h (P (X z))
    have meetZ : X z=Y y :=
      (eq_of_cartesian_graph_data proj (sub_eq_zero.mp fz).symm).symm
    let J := (ContinuousLinearMap.proj 2 : (Fin 3 → ℝ) →L[ℝ] ℝ)-
      (fderiv ℝ g (P (X z))).comp P
    have general (Z : ℂ → Fin 3 → ℝ) (u : ℂ) (anZ : AnalyticAt ℝ Z u)
        (sameP : P (Z u)=P (X z)) :
        HasFDerivAt (immersionGraphDifference Z g) (J.comp (fderiv ℝ Z u)) u := by
      have dZ := anZ.differentiableAt.hasFDerivAt
      have dg : HasFDerivAt g (fderiv ℝ g (P (X z))) (P (Z u)) :=
        by
          rw [sameP]
          exact agz.differentiableAt.hasFDerivAt
      exact ((ContinuousLinearMap.proj 2 : (Fin 3 → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp u dZ).sub
        (dg.comp u (P.hasFDerivAt.comp u dZ))
    have zeroY' : immersionGraphDifference Y g=ᶠ[𝓝 y] 0 := zeroY
    have vanishY : J.comp (fderiv ℝ Y y)=0 :=
      (general Y y ayz (congrArg P meetZ.symm)).fderiv.symm.trans
        (zeroY'.fderiv_eq.trans (by simp))
    rw [show fderiv ℝ f z=J.comp (fderiv ℝ X z) from (general X z az rfl).fderiv]
    apply ContinuousLinearMap.ext
    intro v
    obtain ⟨w,equal⟩ := tangentZ y inside meetZ v
    change J (fderiv ℝ X z v)=0
    rw [equal]
    exact congrArg (fun D:ℂ→L[ℝ] ℝ => D w) vanishY
  have vanishes := analytic_drift_all_zeros_critical_rigid
    (immersionGraphDifference_analytic ax ag) touch flat ca cb eq critical
  filter_upwards [vanishes,exactSet] with z zeroZ exactZ
  obtain ⟨y,hy,equal⟩ := exactZ.mp zeroZ
  exact ⟨y,hy.1,equal⟩

/-- Arbitrary-coordinate version: if all nearby sheet intersections
have equal actual tangent planes, the two minimal germs coincide. -/
theorem minimal_all_contacts_tangent_germs_coincide {X Y : ℂ → Fin 3 → ℝ} {a b : ℂ}
    (hx : ∀ᶠ z in 𝓝 a,(∀ j,HarmonicAt (fun u => X u j) z) ∧ ConformalCoordinateDerivatives X z)
    (hy : ∀ᶠ z in 𝓝 b,(∀ j,HarmonicAt (fun u => Y u j) z) ∧ ConformalCoordinateDerivatives Y z)
    (ix : Injective (fderiv ℝ X a)) (iy : Injective (fderiv ℝ Y b))
    (meet : X a=Y b) (same : (fderiv ℝ X a).range=(fderiv ℝ Y b).range)
    {V₀ V₁ : Set ℂ} (nbd : V₀∈𝓝 b) (v₁nbd : V₁∈𝓝 b)
    (contacts : ∀ᶠ z in 𝓝 a,∀ y∈V₁,X z=Y y →
      (fderiv ℝ X z).range=(fderiv ℝ Y y).range) :
    ∀ᶠ z in 𝓝 a,X z∈Y '' V₀ := by
  obtain ⟨σ,_,minor⟩ := common_coordinate_minor_of_tangent_eq _ _ ix iy same
  let T : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
    ContinuousLinearMap.pi (fun j => ContinuousLinearMap.proj (σ j))
  have inj : Injective T := by
    intro v w equal
    funext k
    obtain ⟨i,rfl⟩ := σ.surjective k
    exact congrFun equal i
  have reg (Z : ℂ → Fin 3 → ℝ) {z:ℂ}
      (hz:(∀ j,HarmonicAt (fun u => Z u j) z) ∧ ConformalCoordinateDerivatives Z z) :
      (∀ j,HarmonicAt (fun u => (T∘Z) u j) z) ∧ ConformalCoordinateDerivatives (T∘Z) z :=
    ⟨fun j => hz.1 (σ j),conformal_reindex_coordinates σ hz.2⟩
  have d (Z : ℂ → Fin 3 → ℝ) {z:ℂ} (hz:∀ j,HarmonicAt (fun u => Z u j) z) :
      fderiv ℝ (T∘Z) z=T.comp (fderiv ℝ Z z) :=
    (T.hasFDerivAt.comp z (analyticAt_pi_iff.mpr
      (fun j => _root_.HarmonicAt.analyticAt (hz j))).differentiableAt.hasFDerivAt).fderiv
  have dx := d X hx.self_of_nhds.1
  have dy := d Y hy.self_of_nhds.1
  have transfer (z y:ℂ) (xz:∀ j,HarmonicAt (fun u => X u j) z)
      (yz:∀ j,HarmonicAt (fun u => Y u j) y)
      (equal:(fderiv ℝ X z).range=(fderiv ℝ Y y).range) (v:ℂ) :
      ∃ w:ℂ,fderiv ℝ (T∘X) z v=fderiv ℝ (T∘Y) y w := by
    have inside : fderiv ℝ X z v∈(fderiv ℝ Y y).range := by rw [← equal]; exact ⟨v,rfl⟩
    obtain ⟨w,hw⟩ := inside
    exact ⟨w,by rw [d X xz,d Y yz]; exact congrArg T hw.symm⟩
  have contact' : ∀ᶠ z in 𝓝 a,∀ y∈V₁∩{y | (∀ j,HarmonicAt (fun u => Y u j) y) ∧
      ConformalCoordinateDerivatives Y y}, (T∘X) z=(T∘Y) y →
      ∀ v:ℂ,∃ w:ℂ,fderiv ℝ (T∘X) z v=fderiv ℝ (T∘Y) y w := by
    filter_upwards [contacts,hx] with z hz xz
    intro y hy equal v
    exact transfer z y xz.1 hy.2.1 (hz y hy.1 (inj equal)) v
  have coincide := regular_minimal_tangency_contacts_rigid
    (hx.mono fun _ h => reg X h) (hy.mono fun _ h => reg Y h)
    (dx ▸ inj.comp ix) (congrArg T meet)
    (transfer a b hx.self_of_nhds.1 hy.self_of_nhds.1 same)
    (by rw [dy]; exact minor) nbd (inter_mem v₁nbd hy) contact'
  filter_upwards [coincide] with z hz
  obtain ⟨y,hy,equal⟩ := hz
  exact ⟨y,hy,inj equal⟩

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.regular_minimal_tangency_contacts_rigid

#print axioms TwoAxisHelicoid.minimal_all_contacts_tangent_germs_coincide
