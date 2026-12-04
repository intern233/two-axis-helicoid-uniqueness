import TwoAxisHelicoid.PaperRegularBoundaryLogWeight
import TwoAxisHelicoid.PaperPhysicalDomainWeightLaplacian

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Function Set Topology Metric Filter Laplacian
open scoped Topology ContDiff Manifold
theorem compact_normalized_log_laplacian_in_chart {K:Set ℂ} (ck:IsCompact K)
    {ρ speedSq:ℂ→ℝ} (sm:∀ z∈K,ContDiffAt ℝ ∞ ρ z)
    (wt:ContinuousOn speedSq K) (wp:∀ z∈K,0<speedSq z)
    (regular:∀ z∈K,ρ z=0→fderiv ℝ ρ z≠0) :
    ∃ C:ℝ,0≤C ∧ ∀ z∈K,0<ρ z→(Δ (fun w=>Real.log (ρ w))) z≤C*speedSq z := by
  let _ : CompactSpace K:=isCompact_iff_compactSpace.mp ck
  let r:=fun p:K=>ρ p
  let l:=fun p:K=>speedSq p
  let U:=planePartial 1 ρ
  let V:=planePartial I ρ
  let J:=fun p:K=>(U p^2+V p^2)/l p
  let B:=fun p:K=>(planePartial 1 U p+planePartial I V p)/l p
  have deriv (e:ℂ) (z:ℂ) (hz:z∈K):ContDiffAt ℝ ∞ (planePartial e ρ) z:=
    ((sm z hz).fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const
  have second(e:ℂ)(z:ℂ)(hz:z∈K):ContDiffAt ℝ ∞ (planePartial e (planePartial e ρ)) z:=
    ((deriv e z hz).fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const
  have val_cont(g:ℂ→ℝ)(s:∀ z∈K,ContDiffAt ℝ ∞ g z):Continuous (fun p:K=>g p):=
    continuousOn_iff_continuous_domRestrict.mp (fun z hz=>(s z hz).continuousAt.continuousWithinAt)
  have cl:Continuous l:=continuousOn_iff_continuous_domRestrict.mp wt
  have ln(p:K):l p≠0:=(wp p p.2).ne'
  have cj:Continuous J:=(((val_cont _ (deriv 1)).pow 2).add ((val_cont _ (deriv I)).pow 2)).div cl ln
  have cb:Continuous B:=((val_cont _ (second 1)).add (val_cont _ (second I))).div cl ln
  have positive(p:K)(zero:r p=0):0<J p:=by
    apply div_pos _ (wp p p.2)
    by_contra! nonpos
    have u:U p=0:=by nlinarith only [nonpos,sq_nonneg (U p),sq_nonneg (V p)]
    have v:V p=0:=by nlinarith only [nonpos,sq_nonneg (U p),sq_nonneg (V p)]
    apply regular p p.2 zero
    ext w
    have hw:w=w.re • (1:ℂ)+w.im • I:=by apply Complex.ext <;> simp
    rw [show (fderiv ℝ ρ p) w=w.re • (fderiv ℝ ρ p) 1+w.im • (fderiv ℝ ρ p) I from by conv_lhs=>rw [hw,map_add,map_smul,map_smul]]
    change w.re • U p + w.im • V p=0
    simp [u,v]
  obtain ⟨C,cp,bound⟩:=compact_regular_boundary_log_weight_bound (K:=(univ:Set K)) isCompact_univ
    (val_cont _ sm) cj cb (fun p _=>positive p)
  refine ⟨C,cp,?_⟩
  intro z hz zp
  let p:K:=⟨z,hz⟩
  have hm:=bound p (mem_univ _) zp
  have secondId:=c2_plane_laplacian_columns ((sm z hz).of_le (show (2:WithTop ℕ∞)≤∞ from by simp))
  rw [DifferentialGeometry.Analysis.laplacian_log ((sm z hz).of_le (by simp)) zp.ne',secondId]
  have wp':=wp z hz
  apply (div_le_iff₀ wp').mp
  calc
    _ = (r p*B p-J p)/(r p)^2 := by dsimp [r,B,J,l,U,V,p,planePartial];field_simp
    _ ≤ C:=hm
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.compact_normalized_log_laplacian_in_chart
