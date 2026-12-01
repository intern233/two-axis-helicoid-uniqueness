import TwoAxisHelicoid.PaperMeromorphicSquareIsomorphismLocal
import TwoAxisHelicoid.PaperMeromorphicSpinGluing
import Mathlib.Geometry.Manifold.VectorBundle.Basic

/-! Meromorphic sections of an arbitrary genuine holomorphic line bundle.
A meromorphic germ is represented in mathlib normal form (value zero at a
pole). This convention makes equality and nonzero sections unambiguous;
all chart and frame coefficients are meromorphic in the genuine atlas. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Function Topology Metric Bundle
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 2600000
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]
variable (E : Y → Type*)
  [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
  [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ)]

def bundleSectionLocalCoefficient (S : ∀ b,E b) (p q : Y) (z : ℂ) : ℂ :=
  (trivializationAt ℂ E q ⟨(chartAt ℂ p).symm z,S ((chartAt ℂ p).symm z)⟩).2

/-- The usual local holomorphic-frame definition, using normalized
representatives of meromorphic germs. -/
def MeromorphicNFBundleSection (S : ∀ b,E b) : Prop :=
  ∀ (p q : Y) (z : ℂ),z∈(chartAt ℂ p).target →
    (chartAt ℂ p).symm z∈(trivializationAt ℂ E q).baseSet →
    MeromorphicNFAt (bundleSectionLocalCoefficient E S p q) z

omit [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ)] in
theorem bundleSectionLocalCoefficient_zero_iff (S : ∀ b,E b) (p q x : Y)
    (hx : x∈(chartAt ℂ p).source) (hq : x∈(trivializationAt ℂ E q).baseSet) :
    bundleSectionLocalCoefficient E S p q (chartAt ℂ p x)=0 ↔ S x=0 := by
  let e:=trivializationAt ℂ E q
  let k:=e.continuousLinearEquivAt ℂ x hq
  change (e ⟨(chartAt ℂ p).symm (chartAt ℂ p x),S ((chartAt ℂ p).symm (chartAt ℂ p x))⟩).2=0 ↔ _
  rw [(chartAt ℂ p).left_inv hx]
  exact map_eq_zero_iff k k.injective

omit [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ)] in
theorem meromorphicNFBundleSection_zero_of_germ [PreconnectedSpace Y]
    (S : ∀ b,E b) (hS : MeromorphicNFBundleSection E S) {p : Y}
    (germ : ∀ᶠ y in 𝓝 p,S y=0) : S=0 := by
  let Z:=interior {y : Y | S y=0}
  have closed : IsClosed Z := by
    apply isClosed_of_closure_subset
    intro x hx
    let e:=chartAt ℂ x
    let a:=trivializationAt ℂ E x
    have xs : x∈e.source:=mem_chart_source ℂ x
    have xt:=e.map_source xs
    have xa : x∈a.baseSet:=mem_baseSet_trivializationAt ℂ E x
    have nearA : e.symm ⁻¹' a.baseSet∈𝓝 (e x) :=
      (e.symm.continuousAt xt).eventually (by
        change a.baseSet∈𝓝 (e.symm (e x))
        rw [e.left_inv xs]
        exact a.open_baseSet.mem_nhds xa)
    obtain ⟨r,rp,sub⟩ := Metric.mem_nhds_iff.mp (inter_mem (e.open_target.mem_nhds xt) nearA)
    let V:=ball (e x) r
    have near : ∀ᶠ y in 𝓝 x,y∈e.source ∧ e y∈V := by
      filter_upwards [e.open_source.mem_nhds xs,(e.continuousAt xs).eventually (ball_mem_nhds _ rp)] with y ys yv using ⟨ys,yv⟩
    obtain ⟨y,⟨ys,yv⟩,hy⟩ := mem_closure_iff_nhds.mp hx _ near
    have sy : ∀ᶠ z in 𝓝 y,S z=0:=mem_interior_iff_mem_nhds.mp hy
    let f:=bundleSectionLocalCoefficient E S x x
    have nf (z : ℂ) (hz : z∈V) : MeromorphicNFAt f z:=hS x x z (sub hz).1 (sub hz).2
    have fy : f=ᶠ[𝓝 (e y)] fun _ => (0:ℂ) := by
      have ey:=e.map_source ys
      have ht : Tendsto e.symm (𝓝 (e y)) (𝓝 y):=by simpa only [e.left_inv ys] using (e.symm.continuousAt ey).tendsto
      filter_upwards [ht.eventually sy,(e.open_target.mem_nhds ey),
        (show e.symm ⁻¹' a.baseSet∈𝓝 (e y) from ht.eventually (a.open_baseSet.mem_nhds (by
          have h: e.symm (e y)∈a.baseSet:=(sub yv).2
          simpa only [e.left_inv ys] using h)))] with z sz _ za
      change (a ⟨e.symm z,S (e.symm z)⟩).2=0
      rw [sz]
      exact (a.continuousLinearEquivAt ℂ (e.symm z) za).map_zero
    have orderY : meromorphicOrderAt f (e y)=⊤ := meromorphicOrderAt_eq_top_iff.mpr (fy.filter_mono nhdsWithin_le_nhds)
    have allZero (z : ℂ) (hz : z∈V) : f z=0 := by
      have hf : MeromorphicOn f V:=fun z hz => (nf z hz).meromorphicAt
      have ho := hf.meromorphicOrderAt_eq_top_of_isPreconnected (convex_ball _ _).isPreconnected yv hz orderY
      by_contra hn
      have h0:=(nf z hz).meromorphicOrderAt_eq_zero_iff.mpr hn
      rw [ho] at h0
      exact WithTop.top_ne_coe h0
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [near] with z hz
    apply (bundleSectionLocalCoefficient_zero_iff E S x x z hz.1 ?_).mp (allZero (e z) hz.2)
    have ha : e.symm (e z)∈a.baseSet:=(sub hz.2).2
    simpa only [e.left_inv hz.1] using ha
  have allZ := (isClopen_iff.mp (show IsClopen Z from ⟨closed,isOpen_interior⟩)).resolve_left
    (show Z.Nonempty from ⟨p,mem_interior_iff_mem_nhds.mpr germ⟩).ne_empty
  funext x
  exact interior_subset (s:={y : Y | S y=0}) (show x∈Z from allZ.symm ▸ mem_univ x)

omit [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ)] in
theorem meromorphicNFBundleSection_finite_order [PreconnectedSpace Y]
    (S : ∀ b,E b) (hS : MeromorphicNFBundleSection E S) (hne : S≠0) (q : Y) :
    meromorphicOrderAt (bundleSectionLocalCoefficient E S q q) (chartAt ℂ q q)≠⊤ := by
  intro ho
  let e:=chartAt ℂ q
  let a:=trivializationAt ℂ E q
  have qs : q∈e.source:=mem_chart_source ℂ q
  have qa : q∈a.baseSet:=mem_baseSet_trivializationAt ℂ E q
  have qn : MeromorphicNFAt (bundleSectionLocalCoefficient E S q q) (e q):=
    hS q q (e q) (e.map_source qs) (by change e.symm (e q)∈a.baseSet;rw [e.left_inv qs];exact qa)
  have hn : bundleSectionLocalCoefficient E S q q=ᶠ[𝓝 (e q)] fun _ => (0:ℂ) :=
    (qn.eventuallyEq_nhdsNE_iff_eventuallyEq_nhds analyticAt_const.meromorphicNFAt).mp
      (meromorphicOrderAt_eq_top_iff.mp ho)
  apply hne
  apply meromorphicNFBundleSection_zero_of_germ E S hS (p:=q)
  filter_upwards [(e.continuousAt qs).eventually hn,e.open_source.mem_nhds qs,a.open_baseSet.mem_nhds qa] with y hy ys ya
  exact (bundleSectionLocalCoefficient_zero_iff E S q q y ys ya).mp hy

omit [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ)] in
theorem meromorphicNFBundleSection_dense_nonzero [PreconnectedSpace Y]
    (S : ∀ b,E b) (hS : MeromorphicNFBundleSection E S) (hne : S≠0) :
    Dense {q : Y | S q≠0} := by
  intro q
  rw [mem_closure_iff_nhds]
  intro U hU
  let e:=chartAt ℂ q
  let a:=trivializationAt ℂ E q
  have qs : q∈e.source:=mem_chart_source ℂ q
  have qa : q∈a.baseSet:=mem_baseSet_trivializationAt ℂ E q
  have qt:=e.map_source qs
  have hs : Tendsto e.symm (𝓝 (e q)) (𝓝 q):=by
    simpa only [e.left_inv qs] using (e.symm.continuousAt qt).tendsto
  have nf : MeromorphicNFAt (bundleSectionLocalCoefficient E S q q) (e q):=
    hS q q (e q) qt (by change e.symm (e q)∈a.baseSet;rw [e.left_inv qs];exact qa)
  have nz := (meromorphicOrderAt_ne_top_iff_eventually_ne_zero nf.meromorphicAt).mp
    (meromorphicNFBundleSection_finite_order E S hS hne q)
  have near : ∀ᶠ z in 𝓝[≠] (e q),e.symm z∈U ∧ e.symm z∈a.baseSet :=
    (hs.eventually (show ∀ᶠ y in 𝓝 q,y∈U ∧ y∈a.baseSet from
      inter_mem hU (a.open_baseSet.mem_nhds qa))).filter_mono nhdsWithin_le_nhds
  obtain ⟨z,hzn,hzU,hza⟩ := (nz.and near).exists
  refine ⟨e.symm z,hzU,?_⟩
  intro hz0
  apply hzn
  change (a ⟨e.symm z,S (e.symm z)⟩).2=0
  rw [hz0]
  exact (a.continuousLinearEquivAt ℂ (e.symm z) hza).map_zero

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.meromorphicNFBundleSection_zero_of_germ
#print axioms TwoAxisHelicoid.Paper.meromorphicNFBundleSection_finite_order

#print axioms TwoAxisHelicoid.Paper.meromorphicNFBundleSection_dense_nonzero
