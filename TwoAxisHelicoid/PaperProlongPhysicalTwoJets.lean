import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.Complex.Basic
import TwoAxisHelicoid.PaperUniformJetPostcomposition
import TwoAxisHelicoid.Vendor.Plateau.Analysis.Calculus.TimeJet.Evolution
import Mathlib.Analysis.Calculus.ContDiff.Operations

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology
open DifferentialGeometry.Analysis
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 600000
set_option maxHeartbeats 3000000

abbrev PlanarJet1 (V:Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]:=V × (ℂ→L[ℝ]V)
abbrev PlanarJet2 (V:Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]:=V × (ℂ→L[ℝ]V) × (ℂ→L[ℝ](ℂ→L[ℝ]V))

private def jet1Field {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (u:ℂ→V) (z:ℂ):PlanarJet1 V:=(u z,fderiv ℝ u z)

private def jet1Prolongation {V W:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (φ:V→W) (q:PlanarJet1 V):PlanarJet1 W:=
  (φ q.1,(fderiv ℝ φ q.1).comp q.2)

private theorem smooth_jet1_prolongation {V W:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {φ:V→W} (sm:ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (jet1Prolongation φ):=
  (sm.comp contDiff_fst).prodMk (((sm.fderiv_right (by simp)).comp contDiff_fst).clm_comp contDiff_snd)

private def doubledJet {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (q:PlanarJet2 V):PlanarJet1 (PlanarJet1 V):=
  ((q.1,q.2.1),q.2.1.prod q.2.2)

private def undoubleJet {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (q:PlanarJet1 (PlanarJet1 V)):PlanarJet2 V:=
  (q.1.1,q.1.2,(ContinuousLinearMap.snd ℝ V (ℂ→L[ℝ]V)).comp q.2)

private theorem jet1_of_composition {V W:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {u:ℂ→V} {φ:V→W} {z:ℂ}
    (sm:DifferentiableAt ℝ φ (u z)) (du:DifferentiableAt ℝ u z):
    jet1Field (φ∘u) z=jet1Prolongation φ (jet1Field u z) := by
  exact Prod.ext rfl (fderiv_comp z sm du)

private theorem doubled_jet2_eq {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (u:ℂ→V)
    {z:ℂ} (su:ContDiffAt ℝ ∞ u z) :
    doubledJet (jet2 u z)=jet1Field (jet1Field u) z := by
  apply Prod.ext
  · rfl
  exact ((su.differentiableAt (by simp)).hasFDerivAt.prodMk
    ((su.fderiv_right (m:=∞) (by simp)).differentiableAt (by simp)).hasFDerivAt).fderiv.symm

/-- The two-jet of a left smooth composition as a genuine continuous map
of a finite collection of curried derivatives. -/
def planarJet2Prolongation {V W:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (φ:V→W):PlanarJet2 V→PlanarJet2 W:=
  undoubleJet ∘ jet1Prolongation (jet1Prolongation φ) ∘ doubledJet

theorem planarJet2Prolongation_smooth {V W:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {φ:V→W} (sm:ContDiff ℝ ∞ φ):
    ContDiff ℝ ∞ (planarJet2Prolongation φ) := by
  have front:ContDiff ℝ ∞ (@doubledJet V _ _):=by
    apply (contDiff_fst.prodMk contDiff_snd.fst).prodMk
    let e : ((ℂ→L[ℝ]V)×(ℂ→L[ℝ](ℂ→L[ℝ]V))) ≃ₗᵢ[ℝ] (ℂ→L[ℝ](V×(ℂ→L[ℝ]V))) := ContinuousLinearMap.prodₗᵢ ℝ
    have sl : ContDiff ℝ ∞ (fun q : (ℂ→L[ℝ]V)×(ℂ→L[ℝ](ℂ→L[ℝ]V)) => e q) := LinearIsometryEquiv.contDiff (𝕜:=ℝ) (E:=(ℂ→L[ℝ]V)×(ℂ→L[ℝ](ℂ→L[ℝ]V))) (F:=ℂ→L[ℝ](V×(ℂ→L[ℝ]V))) e
    exact sl.comp (contDiff_snd : ContDiff ℝ ∞ (fun q:PlanarJet2 V => q.2))
  have back:ContDiff ℝ ∞ (@undoubleJet W _ _):=by
    apply contDiff_fst.fst.prodMk
    exact contDiff_fst.snd.prodMk (contDiff_const.clm_comp contDiff_snd)
  exact back.comp ((smooth_jet1_prolongation (smooth_jet1_prolongation sm)).comp front)

theorem jet2_composition_is_prolonged_field {V W:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {u:ℂ→V} {φ:V→W} (sm:ContDiff ℝ ∞ φ)
    {U:Set ℂ} (op:IsOpen U) (su:ContDiffOn ℝ ∞ u U) {z:ℂ} (hz:z∈U) :
    jet2 (φ∘u) z=planarJet2Prolongation φ (jet2 u z) := by
  have uz:=su.contDiffAt (op.mem_nhds hz)
  have left:undoubleJet (doubledJet (jet2 (φ∘u) z))=jet2 (φ∘u) z:=rfl
  have eq:jet1Field (φ∘u)=ᶠ[𝓝 z] jet1Prolongation φ ∘ jet1Field u:=by
    filter_upwards [op.mem_nhds hz] with w hw
    exact jet1_of_composition (sm.differentiable (by simp) _) ((su.contDiffAt (op.mem_nhds hw)).differentiableAt (by simp))
  have same:jet1Field (jet1Field (φ∘u)) z=jet1Field (jet1Prolongation φ ∘ jet1Field u) z:=
    Prod.ext eq.eq_of_nhds eq.fderiv_eq
  have suj:ContDiffAt ℝ ∞ (jet1Field u) z:=uz.prodMk (uz.fderiv_right (by simp))
  rw [←left,doubled_jet2_eq _ (sm.contDiffAt.comp z uz),same,
    jet1_of_composition ((smooth_jet1_prolongation sm).differentiable (by simp) _) (suj.differentiableAt (by simp))]
  change undoubleJet (jet1Prolongation (jet1Prolongation φ) (jet1Field (jet1Field u) z))=_
  rw [←doubled_jet2_eq _ uz]
  rfl

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.jet2_composition_is_prolonged_field
#print axioms TwoAxisHelicoid.Paper.planarJet2Prolongation_smooth
