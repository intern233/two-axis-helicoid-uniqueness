import TwoAxisHelicoid.PaperSpinDiffeomorphismOrientation
import TwoAxisHelicoid.PaperSpinTransportSphereDisk

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Manifold
open scoped ContDiff Manifold SmoothPlanarSpin
local notation "Rp" => 𝓘(ℝ,ℂ)
variable {X Y:Type} [TopologicalSpace X] [ChartedSpace ℂ X] [TopologicalSpace Y] [ChartedSpace ℂ Y]

def spinPartialJac (c:PartialDiffeomorph Rp Rp X Y ∞) (x:X):ℝ:=LinearMap.det (mfderiv Rp Rp c x).toLinearMap

theorem spinPartialJac_inverse (c:PartialDiffeomorph Rp Rp X Y ∞) {x:X} (hx:x∈c.source):
    spinPartialJac c.symm (c x)*spinPartialJac c x=1:=by
  have ds:=(c.symm.contMDiffOn_toFun.contMDiffAt (c.symm.open_source.mem_nhds (c.map_source hx))).mdifferentiableAt (by simp)
  have df:=(c.contMDiffOn_toFun.contMDiffAt (c.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
  have chain:=spinPlaneDet_comp x ds df
  have germ:(c.symm ∘ c)=ᶠ[𝓝 x] id:=by
    filter_upwards [c.open_source.mem_nhds hx] with y hy using c.left_inv hy
  rw [germ.mfderiv_eq,mfderiv_id] at chain
  exact chain.symm.trans LinearMap.det_id

variable [IsManifold 𝓘(ℂ) ω X] [IsManifold 𝓘(ℂ) ω Y]
theorem spinPartialJac_same_sign_open (c:PartialDiffeomorph Rp Rp X Y ∞) (s:ℝ):
    IsOpen {x:X | x∈c.source ∧ 0<s*spinPartialJac c x}:=by
  apply isOpen_iff_mem_nhds.mpr
  rintro p ⟨ps,hp⟩
  let f:X→Y:=c
  have sm:ContMDiffAt Rp Rp ∞ f p:=c.contMDiffOn_toFun.contMDiffAt (c.open_source.mem_nhds ps)
  have valid:∀ᶠ y in 𝓝 p,y∈(chartAt ℂ p).source ∧ f y∈(chartAt ℂ (f p)).source:=
    Filter.Eventually.and ((chartAt ℂ p).open_source.mem_nhds (mem_chart_source _ _))
      (sm.continuousAt ((chartAt ℂ (f p)).open_source.mem_nhds (mem_chart_source _ _)))
  have cmp (y:X) (h:y∈(chartAt ℂ p).source ∧ f y∈(chartAt ℂ (f p)).source):
      0<s*LinearMap.det (spinMarkLocalDerivative f p y).toLinearMap ↔ 0<s*spinPartialJac c y:=by
    obtain ⟨a,ap,eq⟩:=spinMark_local_det_factor f p y h.1 h.2
    change _ ↔ 0<s*LinearMap.det (spinMarkDerivative f y).toLinearMap
    rw [eq,mul_left_comm,mul_pos_iff_of_pos_left ap]
  have cp:ContinuousAt (spinMarkLocalDerivative f p) p:=(sm.mfderiv_const (by simp:∞+1≤∞)).continuousAt
  have pos:0<s*LinearMap.det (spinMarkLocalDerivative f p p).toLinearMap:=(cmp p ⟨mem_chart_source _ _,mem_chart_source _ _⟩).mpr hp
  have ct:ContinuousAt (fun y=>s*LinearMap.det (spinMarkLocalDerivative f p y).toLinearMap) p:=
    continuousAt_const.mul (ContinuousLinearMap.continuous_det.continuousAt.comp cp)
  filter_upwards [c.open_source.mem_nhds ps,valid,ct (Ioi_mem_nhds pos)] with y ys v sy using ⟨ys,(cmp y v).mp sy⟩

theorem spinPartialJac_product (c:PartialDiffeomorph Rp Rp X Y ∞) {K:Set X} (kc:IsPreconnected K) (domain:K⊆c.source) {x y:X} (kx:x∈K) (ky:y∈K):
    0<spinPartialJac c x*spinPartialJac c y:=by
  let s:=spinPartialJac c x
  have nx:s≠0:=right_ne_zero_of_mul_eq_one (spinPartialJac_inverse c (domain kx))
  have ny:spinPartialJac c y≠0:=right_ne_zero_of_mul_eq_one (spinPartialJac_inverse c (domain ky))
  change 0<s*spinPartialJac c y
  by_contra nh
  have negative:s*spinPartialJac c y<0:=lt_of_le_of_ne (le_of_not_gt nh) (mul_ne_zero nx ny)
  let A: Set X := {p | p∈c.source ∧ 0<s*spinPartialJac c p}
  let B: Set X := {p | p∈c.source ∧ 0<(-s)*spinPartialJac c p}
  have cv:K⊆A∪B:=by
    intro z kz
    have n:spinPartialJac c z≠0:=right_ne_zero_of_mul_eq_one (spinPartialJac_inverse c (domain kz))
    rcases lt_or_gt_of_ne (mul_ne_zero nx n) with nz|pz
    · exact Or.inr ⟨domain kz,by simpa only [neg_mul,Left.neg_pos_iff] using nz⟩
    · exact Or.inl ⟨domain kz,pz⟩
  obtain ⟨z,_,zA,zB⟩:=kc A B (spinPartialJac_same_sign_open c s) (spinPartialJac_same_sign_open c (-s)) cv
    ⟨x,kx,domain kx,mul_self_pos.mpr nx⟩ ⟨y,ky,domain ky,by simpa only [neg_mul,Left.neg_pos_iff] using negative⟩
  exact (not_lt_of_gt zA.2) (by simpa only [neg_mul,Left.neg_pos_iff] using zB.2)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinPartialJac_product
