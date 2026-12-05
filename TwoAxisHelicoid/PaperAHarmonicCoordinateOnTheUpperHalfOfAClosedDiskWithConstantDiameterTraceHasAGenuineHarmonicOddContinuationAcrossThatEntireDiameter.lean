import TwoAxisHelicoid.HarmonicAxisReflection
import TwoAxisHelicoid.PoissonDiskBoundary
import TwoAxisHelicoid.HarmonicClosedDiskHull
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology ComplexConjugate

theorem a_continuous_upper_half_disk_harmonic_coordinate_with_zero_diameter_trace_has_an_odd_harmonic_continuation
    {R:ℝ}(rp:0<R){f:ℂ→ℝ}
    (cont:ContinuousOn f (closedBall 0 R∩{z:ℂ|0≤z.im}))
    (harm:HarmonicOnNhd f (ball 0 R∩{z:ℂ|0<z.im}))
    (zero:∀z∈closedBall (0:ℂ) R,z.im=0 → f z=0):
    ∃F:ℂ→ℝ,HarmonicOnNhd F (ball 0 R) ∧ ContinuousOn F (closedBall 0 R) ∧
      EqOn F f (ball 0 R∩{z:ℂ|0<z.im}) ∧ (∀z:ℂ,F (conj z)= -F z):=by
  let clamp:=fun z:ℂ=> (⟨z.re,max z.im 0⟩:ℂ)
  have cp:Continuous clamp:=by
    have eq:clamp=fun z:ℂ=>(z.re:ℂ)+(max z.im 0:ℝ)*I:=by funext z;apply Complex.ext <;> simp [clamp]
    rw [eq];fun_prop
  have hi(z:ℂ)(h:0≤z.im):clamp z=z:=Complex.ext rfl (max_eq_left h)
  have lo(z:ℂ)(h:z.im≤0):clamp z=(z.re:ℂ):=Complex.ext rfl (max_eq_right h)
  have stay{z:ℂ}(zb:z∈closedBall 0 R):clamp z∈closedBall 0 R∩{q:ℂ|0≤q.im}:=by
    by_cases h:0≤z.im
    · rw [hi z h];exact ⟨zb,h⟩
    · rw [lo z (le_of_not_ge h)]
      refine ⟨?_,by simp⟩
      simpa only [mem_closedBall,dist_zero_right,norm_real,Real.norm_eq_abs] using (abs_re_le_norm z).trans (mem_closedBall_zero_iff.mp zb)
  have cj{z:ℂ}(zb:z∈closedBall 0 R):conj z∈closedBall 0 R:=by simpa only [mem_closedBall,dist_zero_right,norm_conj] using zb
  let B:=fun z:ℂ=>f (clamp z)-f (clamp (conj z))
  have bc:ContinuousOn B (sphere 0 R):=(cont.comp cp.continuousOn (fun z hz=>stay (sphere_subset_closedBall hz))).sub
    (cont.comp (cp.comp continuous_conj).continuousOn (fun z hz=>stay (cj (sphere_subset_closedBall hz))))
  obtain ⟨v,vh,vc,edge⟩:=continuous_disk_dirichlet_solution rp bc
  let F:=fun z:ℂ=>(v z-v (conj z))/2
  have odd(z:ℂ):F (conj z)= -F z:=by dsimp only [F];rw [conj_conj];ring
  have fc:ContinuousOn F (closedBall 0 R):=(vc.sub (vc.comp continuous_conj.continuousOn fun _ hz=>cj hz)).div_const _
  have fh:HarmonicOnNhd F (ball 0 R):=by
    obtain ⟨g,an,re⟩:=vh.exists_analyticOnNhd_ball_re_eq
    have back{z:ℂ}(hz:z∈ball 0 R):conj z∈ball 0 R:=by simpa only [mem_ball,dist_zero_right,norm_conj] using hz
    let G:=fun z:ℂ=>conj (g (conj z))
    have cg:DifferentiableOn ℂ G (ball 0 R):=fun z hz=>(complex_reflected_hasDerivAt (an _ (back hz)).differentiableAt.hasDerivAt).differentiableAt.differentiableWithinAt
    intro z hz
    have hg:=((cg.analyticOnNhd isOpen_ball) z hz).harmonicAt_re
    have vcon:HarmonicAt (fun p=>v (conj p)) z:=(harmonicAt_congr_nhds (by
      filter_upwards [isOpen_ball.mem_nhds hz] with p hp
      change (conj (g (conj p))).re=v (conj p)
      rw [conj_re];exact re (back hp))).mp hg
    have eq:F=((2:ℝ)⁻¹) • (v-fun p=>v (conj p)):=by funext p;change (v p-v (conj p))/2=(2:ℝ)⁻¹*(v p-v (conj p));ring
    rw [eq];exact ((vh z hz).sub vcon).const_smul
  have rim{z:ℂ}(zs:z∈sphere 0 R)(up:0≤z.im):F z=f z:=by
    have cs:conj z∈sphere 0 R:=by simpa only [mem_sphere,dist_zero_right,norm_conj] using zs
    have down:(conj z).im≤0:=by simpa only [conj_im,neg_nonpos] using up
    have real:(clamp (conj z)).im=0:=by rw [lo _ down];rfl
    have val:=zero _ (stay (cj (sphere_subset_closedBall zs))).1 real
    dsimp only [F]
    rw [edge zs,edge cs];dsimp only [B];rw [conj_conj,val,hi z up];ring
  let U:=ball (0:ℂ) R∩{z:ℂ|0<z.im}
  let K:=closedBall (0:ℂ) R∩{z:ℂ|0≤z.im}
  have uo:IsOpen U:=isOpen_ball.inter (isOpen_lt continuous_const continuous_im)
  have kc:IsClosed K:=isClosed_closedBall.inter (isClosed_le continuous_const continuous_im)
  have uk:closure U⊆K:=closure_minimal (fun z hz=>⟨ball_subset_closedBall hz.1,(show 0<z.im from hz.2).le⟩) kc
  have compact:IsCompact (closure U):=(isCompact_closedBall 0 R).of_isClosed_subset isClosed_closure (fun z hz=>(uk hz).1)
  have equal:∀z∈frontier U,F z=f z:=by
    intro z hz
    have cz:=uk hz.1
    by_cases h:0<z.im
    · apply rim _ h.le
      apply mem_sphere.mpr
      apply le_antisymm (mem_closedBall.mp cz.1)
      exact le_of_not_gt (fun hz'=>hz.2 (uo.interior_eq.symm ▸ (show z∈U from ⟨mem_ball.mpr hz',h⟩)))
    · have zi:z.im=0:=le_antisymm (le_of_not_gt h) cz.2
      have co:conj z=z:=Complex.ext (conj_re _) (by simp [zi])
      have he:=odd z
      rw [co] at he
      rw [zero z cz.1 zi];linarith
  have bound {d:ℂ→ℝ}(dc:ContinuousOn d (closure U))(dh:HarmonicOnNhd d U)(dz:∀z∈frontier U,d z=0):
      ∀z∈U,d z≤0:=by
    have q:=DifferentialGeometry.Analysis.le_of_laplacian_nonneg_of_le_frontier compact dc.upperSemicontinuousOn
      (fun z hz=>(dh z (interior_subset hz)).1) (fun z hz=>(dh z (interior_subset hz)).2.self_of_nhds.ge) (fun z hz=>(dz z hz).le)
    exact fun z hz=>q z (subset_closure hz)
  have c1:=fc.mono (fun z hz=>(uk hz).1)
  have c2:=cont.mono uk
  refine ⟨F,fh,fc,?_,odd⟩
  intro z wz
  have q1:=bound (c1.sub c2) (fun t ht=>(fh t ht.1).sub (harm t ht)) (fun p hp=>sub_eq_zero.mpr (equal p hp)) z wz
  have q2:=bound (c2.sub c1) (fun t ht=>(harm t ht).sub (fh t ht.1)) (fun p hp=>sub_eq_zero.mpr (equal p hp).symm) z wz
  change F z-f z≤0 at q1
  change f z-F z≤0 at q2
  linarith
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_continuous_upper_half_disk_harmonic_coordinate_with_zero_diameter_trace_has_an_odd_harmonic_continuation
