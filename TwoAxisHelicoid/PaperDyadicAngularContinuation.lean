import TwoAxisHelicoid.PaperControlledAngularIntervals

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Metric Filter Topology Function Complex
open scoped Topology

/-- A dyadic height-oscillation estimate yields actual angular
continuation with a quantitative cost in the number of angular steps. -/
theorem dyadic_angular_interval_of_low_disks {M:Type*}[TopologicalSpace M][T2Space M]
    (P:M→ℂ)(h:M→ℝ)(cp:Continuous P)(ch:Continuous h)(hp:∀v,0 < h v)
    {δ q D η:ℝ}(dp:0 < δ)(qp:0 < q)(qs:q < 1)(ep:0 < D)(et:0 < η)(j₀:ℕ)
    (loc:IsLocalHomeomorphOn P {v:M|h v < δ*‖P v‖})
    (disks:∀j:ℕ,j₀≤j → let n:ℕ:=2^(2*j+1)+1
      ∀v:M,(2*Real.exp 1)^n*h v < η*‖P v‖ →
      ∃F:C(closedBall (0:ℂ) 1,M),F ⟨0,by simp⟩=v ∧
        ∀z,P (F z)=Complex.exp z*P v ∧ |h (F z)-h v|≤D*q^j*h v):
    ∃θ:ℝ,0 < θ ∧ ∃J:ℕ,∀j:ℕ,J≤j → let n:ℕ:=2^(2*j+1)+1
      ∀(N:ℕ)(y:M),(2*Real.exp 1)^n*((1+D*q^j)^N*h y) < θ*‖P y‖ →
        ∃G:C(Icc (-1:ℝ) 1,M),G ⟨0,by constructor <;> norm_num⟩=y ∧
          ∀t,P (G t)=Complex.exp (((N:ℝ)*(t:ℝ)) • I)*P y ∧ h (G t)≤(1+D*q^j)^N*h y:=by
  let θ:=min η (δ*Real.exp (-1)/2)
  have tp:0 < θ:=lt_min et (by positivity)
  have tend:Tendsto (fun j:ℕ=>D*q^j) atTop (𝓝 0):=by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one qp.le qs).const_mul D
  obtain ⟨j₁,small⟩:=eventually_atTop.mp (tend (gt_mem_nhds zero_lt_one))
  refine ⟨θ,tp,max j₀ j₁,?_⟩
  intro j hj n N y low
  let b:ℝ:=(2*Real.exp 1)^n
  let lam:=1+D*q^j
  have b1:1≤b:=one_le_pow₀ (by linarith [Real.one_le_exp zero_le_one] : 1≤2*Real.exp 1)
  have bp:0 < b:=zero_lt_one.trans_le b1
  have l1:1≤lam:=by dsimp [lam];linarith [mul_pos ep (pow_pos qp j)]
  have lp:0 < lam:=zero_lt_one.trans_le l1
  have l2:lam≤2:=by have e:D*q^j < 1:=small j ((le_max_right _ _).trans hj);dsimp [lam];linarith
  have disk(v:M)(lo:h v < (η/b)*‖P v‖):∃F:C(closedBall (0:ℂ) 1,M),F ⟨0,by simp⟩=v ∧
      ∀z,P (F z)=Complex.exp z*P v ∧ h (F z)≤lam*h v:=by
    have low': b*h v < η*‖P v‖:=by
      have t:=mul_lt_mul_of_pos_left lo bp
      have e:b*(η/b)=η:=by field_simp
      simpa only [←mul_assoc,e] using t
    obtain ⟨F,f0,gr⟩:=disks j ((le_max_left _ _).trans hj) v low'
    refine ⟨F,f0,?_⟩
    intro z
    refine ⟨(gr z).1,?_⟩
    dsimp [lam];linarith [(abs_le.mp (gr z).2).2]
  obtain ⟨F,start,spec⟩:=controlled_joint_complex_sheet_step P h cp ch lp dp (div_pos et bp) loc disk
  apply iterate_angular_sheet_steps P h hp l1 F start spec N y
  let H:=lam^N*h y
  have pos:0 < H:=mul_pos (pow_pos lp _) (hp _)
  change b*H < θ*‖P y‖ at low
  have x:H < (θ/b)*‖P y‖:=by
    rw [div_mul_eq_mul_div]
    exact (lt_div_iff₀ bp).mpr (mul_comm H b ▸ low)
  have small₁:θ/b≤η/b:=div_le_div_of_nonneg_right (min_le_left _ _) bp.le
  have small₂:θ/b≤δ*Real.exp (-1)/lam:=by
    calc
      θ/b ≤ θ:=div_le_self tp.le b1
      _ ≤ δ*Real.exp (-1)/2:=min_le_right _ _
      _ ≤ _:=div_le_div_of_nonneg_left (by positivity) lp l2
  exact x.trans_le (mul_le_mul_of_nonneg_right (le_min small₁ small₂) (norm_nonneg _))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.dyadic_angular_interval_of_low_disks
