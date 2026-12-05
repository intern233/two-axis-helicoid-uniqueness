import TwoAxisHelicoid.PaperStrictContactCompactAnnularGap
import TwoAxisHelicoid.PaperConvexProfileRetainsTwoPlaneTrace
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Metric InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace
/-- A strict local upper contact produces a compactly supported smooth physical
test away from the origin. Its negative traces are confined to one compact
set that misses the entire closed set. -/
theorem localize_strict_two_plane_contact {Z:Set E3} (closed:IsClosed Z) {p:E3}
    (pn:p≠0) (contact:HasStrictTwoPlaneMaximum Z p):
    ∃(ψ:E3→ℝ),ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ (0:E3)∉tsupport ψ ∧
    ∃K:Set E3,IsCompact K ∧ Disjoint K Z ∧ ∃U:Set E3,IsOpen U ∧ p∈U ∧ ∃c:ℝ,0<c ∧
      (∀y∈U,∀v w:E3,inner ℝ v w=0→‖v‖=‖w‖→
        c*‖v‖^2≤fderiv ℝ (fderiv ℝ ψ) y v v+fderiv ℝ (fderiv ℝ ψ) y w w) ∧
      (∀y∉K,∀v w:E3,inner ℝ v w=0→‖v‖=‖w‖→
        0≤fderiv ℝ (fderiv ℝ ψ) y v v+fderiv ℝ (fderiv ℝ ψ) y w w):=by
  obtain ⟨ρ,F,rp,sm,trace,strict⟩:=contact
  let δ:=min ρ ‖p‖/4
  have dp:0<δ:=div_pos (lt_min rp (norm_pos_iff.mpr pn)) (by norm_num)
  have rad:2*δ<ρ:=by dsimp [δ];linarith [min_le_left ρ ‖p‖,lt_min rp (norm_pos_iff.mpr pn)]
  have away:2*δ<‖p‖:=by dsimp [δ];linarith [min_le_right ρ ‖p‖,lt_min rp (norm_pos_iff.mpr pn)]
  obtain ⟨m,mp,ann⟩:=strict_contact_compact_annular_gap closed F sm.continuous dp rad strict
  let b:ContDiffBump p:=⟨δ,2*δ,dp,by linarith⟩
  let G:=fun y:E3=>angularBarrierProfile (F y-m)
  let ψ: E3→ℝ:=(b:E3→ℝ)*G
  let K:=closedBall p (2*δ) ∩ ((ball p δ)ᶜ ∩ {y:E3|m≤F y})
  let U:=ball p δ ∩ {y:E3|(F p+m)/2<F y}
  let c:=Real.smoothTransition ((F p-m)/2)
  have sg:ContDiff ℝ ∞ G:=angularBarrierProfile_smooth.comp (sm.sub contDiff_const)
  have eqnear(y:E3)(inn:y∈ball p δ):
      fderiv ℝ (fderiv ℝ ψ) y=fderiv ℝ (fderiv ℝ G) y:=by
    have e:ψ=ᶠ[𝓝 y]G:=by
      filter_upwards [b.eventuallyEq_one_of_mem_ball inn] with t et
      change b t*G t=G t
      rw [show b t=1 from et,one_mul]
    exact (e.fderiv (𝕜:=ℝ)).fderiv_eq
  have zH(y:E3)(e:ψ=ᶠ[𝓝 y]fun _=>0):(fderiv ℝ (fderiv ℝ ψ) y)=0:=by
    rw [(e.fderiv (𝕜:=ℝ)).fderiv_eq];simp
  refine ⟨ψ,b.contDiff.mul sg,b.hasCompactSupport.mul_right,?_,K,?_,?_,U,?_,?_,c,?_,?_,?_⟩
  · intro hz
    have hh:(0:E3)∈tsupport (b:E3→ℝ):=tsupport_mul_subset_left hz
    rw [b.tsupport_eq,mem_closedBall,dist_zero_left] at hh
    exact (not_le_of_gt away) hh
  · exact (isCompact_closedBall _ _).inter_right (isOpen_ball.isClosed_compl.inter (isClosed_le continuous_const sm.continuous))
  · apply Set.disjoint_left.mpr
    rintro y ⟨d₂,nd₁,hy⟩ yz
    exact (not_lt_of_ge hy) (ann y yz (le_of_not_gt nd₁) d₂)
  · exact isOpen_ball.inter (isOpen_lt continuous_const sm.continuous)
  · exact ⟨mem_ball_self dp,by change (F p+m)/2<F p;linarith⟩
  · exact Real.smoothTransition.pos_of_pos (by linarith)
  · rintro y ⟨inn,hi⟩ v w orth eq
    rw [eqnear y inn]
    have yρ:y∈ball p ρ:=(mem_ball.mp inn).trans (by linarith)
    have e:=convex_activated_test_has_tangent_trace F sm m y v w (trace y yρ v w orth eq)
    have derivative:(deriv angularBarrierProfile (F y-m))=Real.smoothTransition (F y-m):=(angularBarrierProfile_derivative _).deriv
    have high:(F p+m)/2<F y:=hi
    have le:c≤deriv angularBarrierProfile (F y-m):=by
      rw [derivative];exact Real.smoothTransition.monotone (by linarith)
    exact (mul_le_mul_of_nonneg_right le (sq_nonneg _)).trans e
  · intro y out v w orth eq
    by_cases inn:y∈ball p δ
    · rw [eqnear y inn]
      have yρ:y∈ball p ρ:=(mem_ball.mp inn).trans (by linarith)
      exact (mul_nonneg (angularBarrierProfile_differential_sign _).1 (sq_nonneg _)).trans
        (convex_activated_test_has_tangent_trace F sm m y v w (trace y yρ v w orth eq))
    · have e:ψ=ᶠ[𝓝 y]fun _=>0:=by
        by_cases outer:y∈closedBall p (2*δ)
        · have low:F y<m:=lt_of_not_ge (fun h=>out ⟨outer,inn,h⟩)
          filter_upwards [(isOpen_lt sm.continuous continuous_const).mem_nhds low] with t ht
          change b t*angularBarrierProfile (F t-m)=0
          rw [angularBarrierProfile_zero (by change F t<m at ht;linarith),mul_zero]
        · filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds outer] with t ht
          change b t*G t=0
          rw [b.zero_of_le_dist (le_of_not_ge ht),zero_mul]
      simp [zH y e]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.localize_strict_two_plane_contact
