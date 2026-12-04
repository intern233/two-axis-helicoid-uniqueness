import TwoAxisHelicoid.PaperSpinRealInfinityConjugation
import TwoAxisHelicoid.PaperSpinSmoothMapViaCharts
noncomputable section
namespace TwoAxisHelicoid.Paper.SpinOddBranchModel
open Set Filter Complex Topology
open scoped Topology ComplexConjugate ContDiff Manifold
local notation "Rp" => 𝓘(ℝ,ℂ)
variable (B:SpinOddBranchModel) (rs:∀ e∈B.S,e.im=0)

theorem affine_chart_at (q:SpinAffineSheet B.S) : ∃ a:SpinAffineChart B.S,q∈a.chart.source := by
  by_cases h:q.val.1∈B.S
  · exact ⟨_,spinAffineRamifiedChart_center B.S q h⟩
  · exact ⟨_,spinAffineRegularChart_center B.S q h⟩

theorem conj_smooth_finite (q:SpinAffineSheet B.S) :
    ContMDiffAt Rp Rp ∞ (B.conjugateCurve rs) (B.incl q) := by
  let H:=B.conjugateAffine rs
  obtain ⟨a,ha⟩:=B.affine_chart_at q
  obtain ⟨b,hb⟩:=B.affine_chart_at (H q)
  apply spin_real_smooth_via_charts _ (B.finiteChart a) (B.finiteChart b)
    (B.finiteChart_maximal a) (B.finiteChart_maximal b)
    ((finiteOnePointChart_coe_source _ _).mpr ha) ((finiteOnePointChart_coe_source _ _).mpr hb)
    (B.conjugateCurve rs).continuous.continuousAt
  let z:=a.chart q
  have hz:z∈a.chart.target:=a.chart.map_source ha
  let pair:=fun (v : ℂ × ℂ)=>(conj v.1,conj v.2)
  let read:=fun w=>b.read (pair (a.chart.symm w).val)
  have smoothPair:ContDiff ℝ ∞ pair :=
    (Complex.conjCLE.contDiff.comp contDiff_fst).prodMk (Complex.conjCLE.contDiff.comp contDiff_snd)
  have term:ContDiffAt ℝ ∞ b.read (pair (a.chart.symm z).val) := by
    change ContDiffAt ℝ ∞ b.read (H (a.chart.symm (a.chart q))).val
    rw [a.chart.left_inv ha]
    exact ((b.read_hol _ hb).contDiffAt (n:=∞)).restrict_scalars ℝ
  have sm:ContDiffAt ℝ ∞ read z:=term.comp z (smoothPair.contDiffAt.comp z
    (((a.inverse_hol z hz).contDiffAt (n:=∞)).restrict_scalars ℝ))
  have src:H (a.chart.symm z)∈b.chart.source:=by dsimp [z];rw [a.chart.left_inv ha];exact hb
  apply sm.congr_of_eventuallyEq
  filter_upwards [(H.continuous.continuousAt.comp (a.chart.continuousAt_symm hz)) (b.chart.open_source.mem_nhds src)] with w h
  exact b.reads _ h

theorem infinity_chart_domain : B.infinity∈B.atInfinity.source := by
  change OnePoint.infty ∉ OnePoint.some '' (B.E.coord.source)ᶜ
  simp

theorem infinity_coordinate_conjugation :
    B.atInfinity ∘ B.conjugateCurve rs ∘ B.atInfinity.symm =ᶠ[𝓝 0] conj := by
  have h0:(0:ℂ)∈B.atInfinity.target:=B.atInfinity.map_source B.infinity_chart_domain
  filter_upwards [B.infinity_chart_reflects rs,Complex.continuous_conj.continuousAt (by simpa using B.atInfinity.open_target.mem_nhds h0 : B.atInfinity.target∈𝓝 (conj (0:ℂ)))] with w act cw
  change B.atInfinity (B.conjugateCurve rs (B.atInfinity.symm w))=conj w
  rw [act,B.atInfinity.right_inv cw]

theorem conjugateCurve_smooth : ContMDiff Rp Rp ∞ (B.conjugateCurve rs) := by
  intro p
  refine OnePoint.rec (C:=fun q:OnePoint (SpinAffineSheet B.S)=>ContMDiffAt Rp Rp ∞ (B.conjugateCurve rs) q) ?_ (B.conj_smooth_finite rs) p
  apply spin_real_smooth_via_charts _ B.atInfinity B.atInfinity B.infinityChart_maximal B.infinityChart_maximal
    B.infinity_chart_domain B.infinity_chart_domain (B.conjugateCurve rs).continuous.continuousAt
  exact Complex.conjCLE.contDiff.contDiffAt.congr_of_eventuallyEq (B.infinity_coordinate_conjugation rs)

def realReflection : B.Curve≃ₘ^∞⟮Rp,Rp⟯B.Curve where
  toEquiv:=(B.conjugateCurve rs).toEquiv
  contMDiff_toFun:=B.conjugateCurve_smooth rs
  contMDiff_invFun:=B.conjugateCurve_smooth rs

end TwoAxisHelicoid.Paper.SpinOddBranchModel
#print axioms TwoAxisHelicoid.Paper.SpinOddBranchModel.realReflection
