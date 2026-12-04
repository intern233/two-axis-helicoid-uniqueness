import TwoAxisHelicoid.PaperSpinSmoothSliceRegularity
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology
open scoped Topology ContDiff Manifold SmoothPlanarSpin
local notation "Rplane" => 𝓘(ℝ,ℂ)
local notation "PI" => ModelWithCorners.prod 𝓘(ℝ,ℂ) 𝓘(ℝ)
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

def spinTransportedCurveMap (T : PartialDiffeomorph PI PI (Y × ℝ) (Y × ℝ) ∞)
    (u : C(OrientationCircle,Y)) (s:ℝ) (inside : ∀ q,(u q,s)∈T.source) : C(OrientationCircle,Y) :=
  ⟨fun q=>(T (u q,s)).1,continuous_fst.comp (T.toOpenPartialHomeomorph.continuousOn.comp_continuous
    (u.continuous.prodMk continuous_const) inside)⟩

def spinTransportedEmbeddedCircle (T : PartialDiffeomorph PI PI (Y × ℝ) (Y × ℝ) ∞)
    (fixed : ∀ p∈T.source,(T p).2=p.2) (u : SpinEmbeddedCircle Y) (s : ℝ)
    (inside : ∀q,(u.curve.map q,s)∈T.source) : SpinEmbeddedCircle Y := by
  let v := spinTransportedCurveMap T u.curve.map s inside
  have sv : ContMDiff 𝓘(ℝ) Rplane ∞ (circleRealParameter v) := by
    intro t
    have ts := inside (t:OrientationCircle)
    have st := (T.contMDiffOn_toFun _ ts).contMDiffAt (T.open_source.mem_nhds ts)
    exact (st.comp t ((u.smooth t).prodMk contMDiffAt_const)).fst
  let B (y:Y) := (T.symm (y,s)).1
  have eq (q:OrientationCircle) : T (u.curve.map q,s)=(v q,s) :=
    Prod.ext rfl (fixed _ (inside q))
  have recover (q:OrientationCircle) : B (v q)=u.curve.map q := by
    change (T.symm (v q,s)).1=_
    rw [←eq,show T.symm (T (u.curve.map q,s))=(u.curve.map q,s) from T.left_inv (inside q)]
  have smoothB (q:OrientationCircle) : ContMDiffAt Rplane Rplane 1 B (v q) := by
    have tar : (v q,s)∈T.target := eq q ▸ T.map_source (inside q)
    have sts := (T.contMDiffOn_invFun _ tar).contMDiffAt (T.open_target.mem_nhds tar)
    exact ((sts.of_le (by simp)).comp (v q) (contMDiffAt_id.prodMk contMDiffAt_const)).fst
  have rv := spin_regular_transport_by_left_inverse u.curve.map v (sv.of_le (by simp)) smoothB recover u.curve.regular
  exact ⟨⟨v,sv.of_le (by simp),rv⟩,sv,fun {p q} hv=>u.injective ((recover p).symm.trans ((congrArg B hv).trans (recover q)))⟩

theorem spinTransportedEmbeddedCircle_apply (T : PartialDiffeomorph PI PI (Y × ℝ) (Y × ℝ) ∞)
    (fixed : ∀ p∈T.source,(T p).2=p.2) (u : SpinEmbeddedCircle Y) (s:ℝ) (inc : ∀q,(u.curve.map q,s)∈T.source)
    (q:OrientationCircle) : (spinTransportedEmbeddedCircle T fixed u s inc).curve.map q=(T (u.curve.map q,s)).1 := rfl
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinTransportedEmbeddedCircle
