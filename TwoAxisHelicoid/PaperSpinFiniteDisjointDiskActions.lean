import TwoAxisHelicoid.PaperSpinParametrizedDiskCoordinates
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Topology Metric
open scoped Topology ContDiff Manifold
local notation "Rp" => 𝓘(ℝ,ℂ)
variable {Y:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y]

theorem spin_disjoint_actions_glue {ι:Type*} (I:Finset ι) (S:ι→Set Y)
    (dis:∀ i∈I,∀ j∈I,i≠j→Disjoint (S i) (S j))
    (F:ι→Y ≃ₘ^∞⟮Rp,Rp⟯ Y) (fixed:∀ i∈I,∀z∉S i,F i z=z):
    ∃ H:Y ≃ₘ^∞⟮Rp,Rp⟯ Y,(∀i∈I,∀z∈S i,H z=F i z) ∧ (∀z,(∀i∈I,z∉S i)→H z=z) := by
  classical
  induction I using Finset.induction_on with
  | empty=>exact ⟨Diffeomorph.refl Rp Y ∞,by simp,fun _ _=>rfl⟩
  | @insert a A ha ih=>
    obtain ⟨G,localG,offG⟩:=ih (fun i hi j hj=>dis i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj))
      (fun i hi=>fixed i (Finset.mem_insert_of_mem hi))
    have inc (i) (hi:i∈insert a A) (z) (hz:z∈S i):F i z∈S i:=by
      by_contra no
      have eq:F i z=z:=(F i).injective (fixed i hi _ no)
      exact no (eq.symm ▸ hz)
    refine ⟨G.trans (F a),?_,?_⟩
    · intro i hi z zi
      rcases Finset.mem_insert.mp hi with eq|inA
      · subst i
        have avoid:∀j∈A,z∉S j:=by
          intro j hj
          exact Set.disjoint_left.mp (dis a (Finset.mem_insert_self _ _) j (Finset.mem_insert_of_mem hj) (fun e=>ha (e.symm ▸ hj))) zi
        exact congrArg (F a) (offG z avoid)
      · have fi:=inc i (Finset.mem_insert_of_mem inA) z zi
        have neq:i≠a:=fun e=>ha (e ▸ inA)
        have no:F i z∉S a:=Set.disjoint_left.mp (dis i (Finset.mem_insert_of_mem inA) a (Finset.mem_insert_self _ _) neq) fi
        exact (congrArg (F a) (localG i inA z zi)).trans (fixed a (Finset.mem_insert_self _ _) _ no)
    · intro z hz
      exact (congrArg (F a) (offG z (fun i hi=>hz i (Finset.mem_insert_of_mem hi)))).trans
        (fixed a (Finset.mem_insert_self _ _) z (hz a (Finset.mem_insert_self _ _)))

theorem SpinParamDisk.disk_mem_nhds (c:SpinParamDisk Y):c.disk c.radius∈𝓝 c.center:=by
  have dt:ball (0:ℂ) c.radius⊆c.chart.target:=ball_subset_closedBall.trans c.domain
  have op:IsOpen (c.chart.symm '' ball (0:ℂ) c.radius):=
    c.chart.symm.toOpenPartialHomeomorph.isOpen_image_of_subset_source isOpen_ball dt
  have inc:c.center∈c.chart.symm '' ball (0:ℂ) c.radius:=⟨0,mem_ball_self c.radius_pos,rfl⟩
  exact Filter.mem_of_superset (op.mem_nhds inc) (image_mono ball_subset_closedBall)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_disjoint_actions_glue
