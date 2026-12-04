import TwoAxisHelicoid.RadoHarmonicBarrier
import Mathlib.Analysis.Analytic.IsolatedZeros
namespace TwoAxisHelicoid.Paper
open Set Complex Filter Metric Topology InnerProductSpace
open scoped Topology
noncomputable section

/-- A continuous f analytic wherever nonzero has a single holomorphic
extension of its nonzero values throughout the disk. Construction
uses both scalar Dirichlet solutions and the identity principle. -/
theorem rado_analytic_representative (f : ℂ → ℂ) (c : ℂ) (r : ℝ)
    (rp : 0<r) (cf : ContinuousOn f (closedBall c r))
    (hol : ∀ z∈ball c r,f z≠0 → AnalyticAt ℂ f z)
    (alive : ∃ z∈ball c r,f z≠0) :
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G (ball c r) ∧ ∀ z∈ball c r, f z≠0 → G z=f z := by
  obtain ⟨h,hh,hr⟩ := rado_harmonic_replacement f (fun z => (f z).re) c r rp cf (continuous_re.comp_continuousOn cf) hol
    (fun z hz hn => (hol z hz hn).harmonicAt_re)
  obtain ⟨k,kh,ki⟩ := rado_harmonic_replacement f (fun z => (f z).im) c r rp cf (continuous_im.comp_continuousOn cf) hol
    (fun z hz hn => (hol z hz hn).harmonicAt_im)
  obtain ⟨A,an,real⟩ := hh.exists_analyticOnNhd_ball_re_eq
  have reEq (z : ℂ) (hz : z∈ball c r) : (A z).re=h z := real hz
  obtain ⟨p,pb,pn⟩ := alive
  have cfp := cf.continuousAt (mem_of_superset (isOpen_ball.mem_nhds pb) ball_subset_closedBall)
  have nh := inter_mem (isOpen_ball.mem_nhds pb) (cfp.preimage_mem_nhds (isOpen_ne.mem_nhds pn))
  obtain ⟨s,sp,small⟩ := Metric.mem_nhds_iff.mp nh
  have sub (z : ℂ) (hz : z∈ball p s) : z∈ball c r ∧ f z≠0 := small hz
  let D := fun z => A z-f z
  have dh : AnalyticOnNhd ℂ D (ball p s) :=
    fun z hz => (an z (sub z hz).1).sub (hol z (sub z hz).1 (sub z hz).2)
  obtain ⟨b,constant⟩ := dh.eq_const_of_re_eq_const (c₀:=0) (fun z hz => by
    rw [show (D z).re=(A z).re-(f z).re from rfl,reEq z (sub z hz).1,hr z (sub z hz).1 (sub z hz).2,sub_self])
    isOpen_ball ((convex_ball p s).isConnected ⟨p,mem_ball_self sp⟩)
  let G := fun z => A z-b
  have ga : AnalyticOnNhd ℂ G (ball c r) := fun z hz => (an z hz).sub analyticAt_const
  have onSmall (z : ℂ) (hz : z∈ball p s) : G z=f z := by
    change A z-b=f z
    have h : A z-f z=b := constant z hz
    rw [←h];ring
  have br : b.re=0 := by
    have q : A p-f p=b := constant p (mem_ball_self sp)
    rw [←q,Complex.sub_re,reEq p pb,hr p pb pn,sub_self]
  have imA : AnalyticOnNhd ℝ (fun z => (G z).im) (ball c r) :=
    fun z hz => _root_.HarmonicAt.analyticAt (ga z hz).harmonicAt_im
  have imK : AnalyticOnNhd ℝ k (ball c r) := fun z hz => _root_.HarmonicAt.analyticAt (kh z hz)
  have imAll := imA.eqOn_of_preconnected_of_eventuallyEq imK (convex_ball c r).isPreconnected pb (by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self sp : p∈ball p s)] with z hz
    exact (congrArg Complex.im (onSmall z hz)).trans (ki z (sub z hz).1 (sub z hz).2).symm)
  refine ⟨G,ga,fun z hz hn => Complex.ext ?_ ((imAll hz).trans (ki z hz hn))⟩
  change (A z-b).re=(f z).re
  rw [Complex.sub_re,br,sub_zero,reEq z hz,hr z hz hn]

/-- A boundary on which the zero extension is continuous has isolated
points if it separates analytic nonzero values from zero. This form
of Radó's theorem needs no geometric regularity of the boundary. -/
theorem rado_isolated_boundary {U : Set ℂ} (op : IsOpen U) (f : ℂ → ℂ) (c : ℂ) (r : ℝ)
    (rp : 0<r) (cf : ContinuousOn f (closedBall c r))
    (hol : ∀ z∈ball c r,f z≠0 → AnalyticAt ℂ f z)
    (nonzero : ∀ z∈ball c r, f z≠0 ↔ z∈U)
    (bd : c∈frontier U) : ∀ᶠ z in 𝓝[≠] c, z∉frontier U := by
  have front (z : ℂ) (hz : z∈ball c r) (h : z∈frontier U) :
      ∃ᶠ w in 𝓝 z, w∈U ∧ w∈ball c r :=
    (mem_closure_iff_frequently.mp h.1).and_eventually (isOpen_ball.mem_nhds hz)
  obtain ⟨p,up,pb⟩ := (front c (mem_ball_self rp) bd).exists
  have np := (nonzero p pb).2 up
  obtain ⟨G,ag,agree⟩ := rado_analytic_representative f c r rp cf hol ⟨p,pb,np⟩
  have zero (z : ℂ) (hz : z∈ball c r) (h : z∈frontier U) : G z=0 := by
    have same := (front z hz h).mono (fun w hw => agree w hw.2 ((nonzero w hw.2).2 hw.1))
    have cfz := cf.continuousAt (mem_of_superset (isOpen_ball.mem_nhds hz) ball_subset_closedBall)
    have eq := tendsto_nhds_unique_of_frequently_eq (ag z hz).continuousAt.tendsto cfz.tendsto same
    exact eq.trans (not_ne_iff.mp (fun hn => h.2 (mem_interior_iff_mem_nhds.mpr (op.mem_nhds ((nonzero z hz).1 hn)))))
  have iso := (ag c (mem_ball_self rp)).eventually_eq_zero_or_eventually_ne_zero
  rcases iso with vanish|isolated
  · have all := ag.eqOn_of_preconnected_of_eventuallyEq (analyticOnNhd_const (v:=0))
      (convex_ball c r).isPreconnected (mem_ball_self rp) vanish
    exact False.elim (np ((agree p pb np).symm.trans (all pb)))
  · filter_upwards [isolated,mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self rp : c∈ball c r))] with z hn hz
    exact fun h => hn (zero z hz h)

end
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.rado_isolated_boundary
