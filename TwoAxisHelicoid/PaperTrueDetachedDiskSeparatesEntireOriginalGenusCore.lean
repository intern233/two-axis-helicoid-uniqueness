import TwoAxisHelicoid.PaperEscapingDetachedCentralDisksAcrossTheRawOrigin
import TwoAxisHelicoid.NormalPlaneComplexCoordinates
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology RealInnerProductSpace

/-- A genuine detached graph separates the whole original component containing
the core. The sign is strict at every core point, even inside the collapsing
central layer; the reference height is the value of the actual chart at
the same horizontal coordinate as the point. -/
theorem DetachedFlatMaterialDisk.core_on_one_strict_side
    {M:Type*}[TopologicalSpace M]{Y N:M→E3}{core:M}{A T ε:ℝ}
    (D:DetachedFlatMaterialDisk Y N core A T ε)(inj:Injective Y)(yc:Continuous Y)
    (un:‖N D.p‖=1)(wide:A+ε≤T):
    let m:=N D.p
    let V:=connectedComponentIn (Y ⁻¹' ball 0 A) core
    let H:=fun q=>inner ℝ (Y q-Y (D.chart (fixedNormalProjection m (Y q-Y D.p)))) m
    (∀q∈V,0 < H q) ∨ (∀q∈V,H q<0):=by
  intro m V H
  let P:=fixedNormalProjection m
  let u:=fun q=>P (Y q-Y D.p)
  have uc:Continuous u:=P.continuous.comp (yc.sub continuous_const)
  have inBall(q:M)(hq:q∈V):u q∈ball 0 T:=by
    have small:‖Y q‖<A:=mem_ball_zero_iff.mp (connectedComponentIn_subset (Y ⁻¹' ball 0 A) core hq)
    have proj:‖u q‖≤‖Y q-Y D.p‖:=by
      change ‖fixedNormalProjection m _‖≤_
      rw [←normalReferencePlane_projection un]
      exact (normalReferencePlane m).norm_orthogonalProjectionOnto_apply_le _
    exact mem_ball_zero_iff.mpr (proj.trans_lt ((norm_sub_le _ _).trans_lt (by linarith only [small,D.center,wide])))
  have chartC:ContinuousOn (D.chart ∘ u) V:=D.continuous.comp uc.continuousOn inBall
  have hc:ContinuousOn H V:=(yc.continuousOn.sub (yc.continuousOn.comp chartC (mapsTo_univ _ _))).inner continuousOn_const
  have nz(q:M)(hq:q∈V):H q≠0:=by
    intro zero
    have ort:inner ℝ (u q) m=0:=by
      change inner ℝ (fixedNormalProjection m _) m=0
      rw [←normalReferencePlane_projection un]
      exact (normalReferencePlane_mem _ _).mp (Subtype.property _)
    obtain ⟨apart,_,_,graph⟩:=D.graph (u q) (inBall q hq) ort
    have equal:P (Y q-Y D.p)=P (Y (D.chart (u q))-Y D.p):=graph.symm
    have difference:P (Y q-Y (D.chart (u q)))=0:=by
      rw [show Y q-Y (D.chart (u q))=(Y q-Y D.p)-(Y (D.chart (u q))-Y D.p) by abel,map_sub,equal,sub_self]
    change fixedNormalProjection m _=0 at difference
    change inner ℝ (Y q-Y (D.chart (u q))) m=0 at zero
    rw [fixedNormalProjection_apply,projectedTangentVelocity,zero,zero_smul,sub_zero] at difference
    exact apart (inj (sub_eq_zero.mp difference) ▸ hq)
  by_cases side:∀q∈V,0 < H q
  · exact Or.inl side
  right
  push Not at side
  obtain ⟨p,hp,neg⟩:=side
  intro q hq
  by_contra! above
  obtain ⟨v,hv,eq⟩:=(show IsPreconnected V from isPreconnected_connectedComponentIn).intermediate_value hp hq hc (show 0∈Icc (H p) (H q) from ⟨neg,above⟩)
  exact nz v hv eq
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.DetachedFlatMaterialDisk.core_on_one_strict_side

