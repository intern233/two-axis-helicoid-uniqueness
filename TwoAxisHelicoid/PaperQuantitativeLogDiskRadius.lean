import TwoAxisHelicoid.PaperIteratedComplexSheetSteps

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Metric Filter Topology Function Complex
open scoped Topology

theorem growing_log_disk_of_local_low_steps {M:Type*}[TopologicalSpace M][T2Space M]
    (P:M→ℂ)(h:M→ℝ)(cp:Continuous P)(ch:Continuous h)(hp:∀y,0 < h y)
    {δ η:ℝ}(dp:0 < δ)(ep:0 < η)
    (loc:IsLocalHomeomorphOn P {v:M|h v < δ*‖P v‖})
    (disks:∀y:M,h y < η*‖P y‖ → ∃F:C(closedBall (0:ℂ) 1,M),F ⟨0,by simp⟩=y ∧
      ∀z,P (F z)=Complex.exp z*P y ∧ h (F z)≤2*h y):
    ∃θ:ℝ,0 < θ ∧ ∀(n:ℕ)(_hn:0 < n)(y:M),(2*Real.exp 1)^n*h y < θ*‖P y‖ →
      ∃G:C(closedBall (0:ℂ) (n:ℝ),M),G ⟨0,mem_closedBall_self (Nat.cast_nonneg n)⟩=y ∧
        ∀z,P (G z)=Complex.exp (z:ℂ)*P y ∧ h (G z)≤2^n*h y:=by
  obtain ⟨θ,tp,F,start,spec⟩:=jointly_continuous_complex_sheet_step P h cp ch dp ep loc disks
  refine ⟨θ,tp,?_⟩
  intro n hn y low
  obtain ⟨G,g0,gr⟩:=iterate_complex_sheet_steps P h hp tp F start spec n y low
  have np:0 < (n:ℝ):=by exact_mod_cast hn
  let j:closedBall (0:ℂ) (n:ℝ)→closedBall (0:ℂ) 1:=fun z=>⟨(z:ℂ)/(n:ℂ),by
    rw [mem_closedBall_zero_iff,norm_div,Complex.norm_natCast]
    exact (div_le_one np).mpr (mem_closedBall_zero_iff.mp z.2)⟩
  have cj:Continuous j:=(continuous_subtype_val.div_const (n:ℂ)).subtype_mk _
  refine ⟨⟨G ∘ j,G.continuous.comp cj⟩,?_,?_⟩
  · apply Eq.trans _ g0
    apply congrArg G
    apply Subtype.ext
    exact zero_div _
  intro z
  have eq:Complex.exp ((j z):ℂ)^n=Complex.exp (z:ℂ):=by
    rw [←Complex.exp_nat_mul]
    apply congrArg Complex.exp
    change (n:ℂ)*((z:ℂ)/(n:ℂ))=z
    field_simp [show (n:ℂ)≠0 by exact_mod_cast hn.ne']
  exact ⟨(gr (j z)).1.trans (congrArg (·*P y) eq),(gr (j z)).2⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.growing_log_disk_of_local_low_steps
