import TwoAxisHelicoid.PaperClosedMinimalHalfspace
import TwoAxisHelicoid.PaperHeightLevelDomains
import Mathlib.Topology.Order.IntermediateValue

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Complex Filter Topology Matrix InnerProductSpace
open scoped Topology ContDiff Manifold

private def negativeCenteredHeight (c:ℝ) : HelicoidSpatialFrame :=
  ⟨(LinearIsometryEquiv.neg ℝ : (Fin 3→ℝ) ≃ₗᵢ[ℝ] (Fin 3→ℝ)).toContinuousLinearEquiv,
   fun x y=>by change (-x) ⬝ᵥ (-y)=x ⬝ᵥ y; rw [neg_dotProduct,dotProduct_neg,neg_neg], ![0,0,c]⟩

private theorem negativeCenteredHeight_coord (c:ℝ) (p:Fin 3→ℝ):
    (negativeCenteredHeight c).homeo p 2=c-p 2:=by
  change c + -p 2 = _
  ring

private theorem PaperSurface.positive_height_gap (s:PaperSurface) (positive:∀ p,0<s.position p 2):
    ∃ b:ℝ,0<b ∧ ∀p,b≤s.position p 2:=by
  have localData : ∀q∈range s.position,∃ (Y:ℂ→Fin 3→ℝ) (z:ℂ),Y z=q ∧ (∀ᶠ w in 𝓝 z,Y w∈range s.position) ∧
      (∀j,HarmonicAt (fun w=>Y w j) z) ∧ ConformalCoordinateDerivatives Y z ∧ Injective (fderiv ℝ Y z):=by
    rintro _ ⟨p,rfl⟩
    obtain ⟨S,manifold,charts⟩:=punctured_torus_minimal_induced_harmonic_atlas s.topologicalType s.smooth s.immersion s.minimal
    let : ChartedSpace ℂ s.carrier:=S
    let : IsManifold 𝓘(ℂ,ℂ) ω s.carrier:=manifold
    let e:=chartAt ℂ p
    have mem:p∈e.source:=mem_chart_source ℂ p
    exact ⟨s.position ∘ e.symm,e p,congrArg s.position (e.left_inv mem),
      Eventually.of_forall (fun w=>mem_range_self (e.symm w)),charts e (chart_mem_atlas ℂ p) _ (e.map_source mem)⟩
  obtain ⟨b,bp,all⟩:=closed_positive_minimal_set_has_height_gap s.closedEmbedding.isClosed_range
    (by rintro _ ⟨p,rfl⟩;exact positive p) localData
  exact ⟨b,bp,fun p=>all _ (mem_range_self p)⟩

/-- The height of every unmarked paper surface is unbounded above before
using either a line symmetry or any asymptotic end information. -/
theorem PaperSurface.height_unbounded_above (s:PaperSurface) (t:ℝ) : ∃ p,t<s.position p 2:=by
  let := punctured_torus_is_path_connected s.modelTorus
  let : ConnectedSpace s.carrier:=s.topologicalType.symm.surjective.connectedSpace s.topologicalType.symm.continuous
  let H:=fun p:s.carrier=>s.position p 2
  let S:=range H
  let c:=sSup S
  by_contra! small
  have bd:BddAbove S:=⟨t,by rintro _ ⟨p,rfl⟩;exact small p⟩
  have upper (p:s.carrier):H p≤c:=le_csSup bd (mem_range_self p)
  let ident:HelicoidSpatialFrame:=⟨ContinuousLinearEquiv.refl ℝ _,fun _ _=>rfl,0⟩
  have unattained (p:s.carrier):H p<c:=by
    apply lt_of_le_of_ne (upper p)
    intro eq
    apply s.frame_height_no_local_max ident p
    apply Eventually.of_forall
    intro q
    change 0+s.position q 2≤0+s.position p 2
    have:=upper q
    change H q≤c at this
    simpa only [zero_add] using (this.trans eq.ge)
  let F:=negativeCenteredHeight c
  have hF (p:s.carrier):(s.transport F).position p 2=c-H p:=negativeCenteredHeight_coord c _
  obtain ⟨b,bp,below⟩:=(s.transport F).positive_height_gap (fun p=>(hF p).symm ▸ sub_pos.mpr (unattained p))
  have csmall:c≤c-b:=csSup_le (range_nonempty H) (by
    rintro _ ⟨p,rfl⟩
    have h:=below p
    rw [hF] at h
    linarith)
  linarith

/-- Every affine height in an orthogonal frame takes every real value on a
properly embedded minimal punctured torus. -/
theorem PaperSurface.frame_height_surjective (s:PaperSurface) (F:HelicoidSpatialFrame) :
    Surjective (fun p:s.carrier=>F.homeo (s.position p) 2):=by
  let M:=s.transport F
  let H:=fun p:s.carrier=>M.position p 2
  let N:=negativeCenteredHeight 0
  let := punctured_torus_is_path_connected s.modelTorus
  let : ConnectedSpace s.carrier:=s.topologicalType.symm.surjective.connectedSpace s.topologicalType.symm.continuous
  have ct:Continuous H:=(continuous_apply 2).comp M.closedEmbedding.continuous
  intro t
  obtain ⟨p,hp⟩:=(M.transport N).height_unbounded_above (-t)
  obtain ⟨q,hq⟩:=M.height_unbounded_above t
  have e:(M.transport N).position p 2=0-H p:=negativeCenteredHeight_coord 0 _
  rw [e] at hp
  exact intermediate_value_univ (X:=s.carrier) (f:=H) p q ct ⟨by linarith,hq.le⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.PaperSurface.height_unbounded_above
#print axioms TwoAxisHelicoid.Paper.PaperSurface.frame_height_surjective

