import TwoAxisHelicoid.PaperSpinTrimmedSphereData

noncomputable section
namespace TwoAxisHelicoid.Paper.SpinHoledSphere
open Set Function Metric
open scoped Manifold ContDiff
variable {J:Type} (B:SpinHoledSphere J)
def insideRadius (j:J):ℝ:=(B.cut j+(B.disk j).radius)/2
theorem cut_lt_inside (j:J):B.cut j<B.insideRadius j:=by dsimp [insideRadius];linarith [B.margin j]
theorem inside_lt_margin (j:J):B.insideRadius j<(B.disk j).radius:=by dsimp [insideRadius];linarith [B.margin j]

def trimSet (H:Set J):SpinHoledSphere J:=by
  classical
  refine {disk:=B.disk, cut:=fun j=>if j∈H then B.insideRadius j else B.cut j, positive:=?_, margin:=?_, apart:=B.apart}
  · intro j;split
    · exact (B.positive j).trans (B.cut_lt_inside j)
    · exact B.positive j
  · intro j;split
    · exact B.inside_lt_margin j
    · exact B.margin j

theorem trimSet_cut (H:Set J) {j:J} (hj:j∈H):(B.trimSet H).cut j=B.insideRadius j:=by classical simp [trimSet,hj]
theorem trimSet_unchanged (H:Set J) {j:J} (hj:j∉H):(B.trimSet H).cut j=B.cut j:=by classical simp [trimSet,hj]
theorem trimSet_grows (H:Set J) (j:J):B.cut j≤(B.trimSet H).cut j:=by
  by_cases m:j∈H
  · rw [B.trimSet_cut H m];exact (B.cut_lt_inside j).le
  · rw [B.trimSet_unchanged H m]

theorem trimSet_core_subset (H:Set J):(B.trimSet H).core⊆B.core:=by
  rintro x hx m
  obtain ⟨j,z,hz,rfl⟩:=mem_iUnion.mp m
  exact hx (mem_iUnion.mpr ⟨j,z,ball_subset_ball (B.trimSet_grows H j) hz,rfl⟩)

theorem trimSet_cover (H:Set J):B.core=(B.trimSet H).core∪⋃j:↥H,B.collarShell j.1 (B.insideRadius j.1):=by
  apply le_antisymm _ (union_subset (B.trimSet_core_subset H) (iUnion_subset (fun j:↥H=>B.collarShell_core j.1 (B.inside_lt_margin j.1).le)))
  intro x xc
  by_cases m:x∈(B.trimSet H).core
  · exact Or.inl m
  · change ¬x∉⋃j,(B.trimSet H).openHole j at m
    obtain ⟨j,z,hz,rfl⟩:=mem_iUnion.mp (not_not.mp m)
    have lb:B.cut j≤‖z‖:=le_of_not_gt (fun n=>xc (mem_iUnion.mpr ⟨j,z,by simpa only [mem_ball,dist_zero_right] using n,rfl⟩))
    have ub:‖z‖<(B.trimSet H).cut j:=by simpa only [mem_ball,dist_zero_right] using hz
    have selected:j∈H:=by by_contra h;rw [B.trimSet_unchanged H h] at ub;exact lb.not_gt ub
    exact Or.inr (mem_iUnion.mpr ⟨⟨j,selected⟩,z,⟨lb,(ub.trans_eq (B.trimSet_cut H selected)).le⟩,rfl⟩)

theorem trimSet_old_circle_disjoint (H:Set J) {j:J} (m:j∈H):Disjoint (B.circle j) (B.trimSet H).core:=by
  apply disjoint_left.mpr
  rintro _ ⟨z,hz,rfl⟩ h
  have normz:‖z‖=B.cut j:=by simpa only [mem_sphere,dist_zero_right] using hz
  exact h (mem_iUnion.mpr ⟨j,z,by rw [mem_ball,dist_zero_right,B.trimSet_cut H m,normz];exact B.cut_lt_inside j,rfl⟩)

theorem trimSet_other_circle (H:Set J) {j:J} (m:j∉H):(B.trimSet H).circle j=B.circle j:=
  congrArg (fun r=>(B.disk j).chart.symm '' sphere (0:ℂ) r) (B.trimSet_unchanged H m)

theorem trimSet_collar_inter (H:Set J) {j:J} (m:j∈H):
    (B.trimSet H).core∩B.collarShell j (B.insideRadius j)=(B.trimSet H).circle j:=by
  let C:=B.trimSet H
  have eq:C.cut j=B.insideRadius j:=B.trimSet_cut H m
  ext y;constructor
  · rintro ⟨part,⟨z,zlo,rfl⟩⟩
    have lo:C.cut j≤‖z‖:=le_of_not_gt (fun n=>part (mem_iUnion.mpr ⟨j,z,by simpa only [mem_ball,dist_zero_right] using n,rfl⟩))
    exact ⟨z,by rw [mem_sphere,dist_zero_right,eq];exact zlo.2.antisymm (eq ▸ lo),rfl⟩
  · intro c;refine ⟨C.circle_inside j c,?_⟩
    obtain ⟨z,hz,rfl⟩:=c
    have normz:‖z‖=B.insideRadius j:=by rw [mem_sphere,dist_zero_right] at hz;exact hz.trans eq
    exact ⟨z,⟨normz ▸ (B.cut_lt_inside _).le,normz.le⟩,rfl⟩
end TwoAxisHelicoid.Paper.SpinHoledSphere
#print axioms TwoAxisHelicoid.Paper.SpinHoledSphere.trimSet_cover
#print axioms TwoAxisHelicoid.Paper.SpinHoledSphere.trimSet_collar_inter
