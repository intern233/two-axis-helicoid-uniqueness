import TwoAxisHelicoid.PaperSpinHoledSphereSeamCollars
noncomputable section
namespace TwoAxisHelicoid.Paper.SpinHoledSphere
open Set Function Metric
open scoped ContDiff Manifold
variable {I:Type} (A:SpinHoledSphere I)

def trimHole (i:I) {t:ℝ} (hr:A.cut i<t) (ht:t<(A.disk i).radius):SpinHoledSphere I:=by
  classical
  refine {disk:=A.disk,cut:=Function.update A.cut i t,positive:=?_,margin:=?_,apart:=A.apart}
  · intro k;by_cases e:k=i
    · subst k;simpa only [Function.update_self] using (A.positive i).trans hr
    · simpa only [Function.update_of_ne e] using A.positive k
  · intro k;by_cases e:k=i
    · subst k;simpa only [Function.update_self] using ht
    · simpa only [Function.update_of_ne e] using A.margin k

theorem trim_cut (i:I) {t:ℝ} (hr:A.cut i<t) (ht:t<(A.disk i).radius):(A.trimHole i hr ht).cut i=t:=by
  classical
  exact Function.update_self ..

theorem trim_cut_other (i:I) {t:ℝ} (hr:A.cut i<t) (ht:t<(A.disk i).radius) {k:I} (ne:k≠i):
    (A.trimHole i hr ht).cut k=A.cut k:=by
  classical
  exact Function.update_of_ne ne .. 

def collarShell (i:I) (t:ℝ):Set SpinRiemannSphere:=(A.disk i).chart.symm '' {z:ℂ| A.cut i≤‖z‖ ∧ ‖z‖≤t}

theorem collarShell_core (i:I) {t:ℝ} (ht:t≤(A.disk i).radius):A.collarShell i t⊆A.core:=by
  rintro _ ⟨z,h,rfl⟩;exact A.disk_annulus_core i h.1 (h.2.trans ht)

theorem trimmed_core_subset (i:I) {t:ℝ} (hr:A.cut i<t) (ht:t<(A.disk i).radius):(A.trimHole i hr ht).core⊆A.core:=by
  intro p hp q
  obtain ⟨k,z,hz,rfl⟩:=mem_iUnion.mp q
  apply hp
  refine mem_iUnion.mpr ⟨k,z,?_,rfl⟩
  by_cases e:k=i
  · subst k;rw [A.trim_cut i hr ht];exact (ball_subset_ball hr.le) hz
  · rw [A.trim_cut_other i hr ht e];exact hz

theorem trim_union (i:I) {t:ℝ} (hr:A.cut i<t) (ht:t<(A.disk i).radius):
    A.core=(A.trimHole i hr ht).core∪A.collarShell i t:=by
  apply le_antisymm _ (union_subset (A.trimmed_core_subset i hr ht) (A.collarShell_core i ht.le))
  intro p hp
  by_cases h:p∈(A.trimHole i hr ht).core
  · exact Or.inl h
  · change ¬p∉⋃k,(A.trimHole i hr ht).openHole k at h
    obtain ⟨k,z,hz,rfl⟩:=mem_iUnion.mp (not_not.mp h)
    by_cases same:k=i
    · subst k
      rw [A.trim_cut i hr ht,mem_ball,dist_zero_right] at hz
      refine Or.inr ⟨z,⟨le_of_not_gt ?_,hz.le⟩,rfl⟩
      intro lt;exact hp (mem_iUnion.mpr ⟨i,z,(by rw [mem_ball,dist_zero_right];exact lt),rfl⟩)
    · exact False.elim (hp (mem_iUnion.mpr ⟨k,z,(by rw [A.trim_cut_other i hr ht same] at hz;exact hz),rfl⟩))

theorem trim_inter (i:I) {t:ℝ} (hr:A.cut i<t) (ht:t<(A.disk i).radius):
    (A.trimHole i hr ht).core∩A.collarShell i t=(A.trimHole i hr ht).circle i:=by
  let B:=A.trimHole i hr ht
  have eq:B.cut i=t:=A.trim_cut i hr ht
  ext p;constructor
  · rintro ⟨h,⟨z,hz,rfl⟩⟩
    have low:t≤‖z‖:=le_of_not_gt (fun lt=>h (mem_iUnion.mpr ⟨i,z,(by rw [mem_ball,dist_zero_right,eq];exact lt),rfl⟩))
    exact ⟨z,(by rw [mem_sphere,dist_zero_right,eq];exact hz.2.antisymm low),rfl⟩
  · intro h
    refine ⟨B.circle_inside i h,?_⟩
    obtain ⟨z,hz,rfl⟩:=h
    rw [mem_sphere,dist_zero_right,eq] at hz
    exact ⟨z,⟨hz ▸ hr.le,hz.le⟩,rfl⟩

theorem trim_circle_other (i:I) {t:ℝ} (hr:A.cut i<t) (ht:t<(A.disk i).radius) {k:I} (ne:k≠i):
    (A.trimHole i hr ht).circle k=A.circle k:=congrArg (fun u=>(A.disk k).chart.symm '' sphere 0 u) (A.trim_cut_other i hr ht ne)

theorem other_circle_avoids_shell (i:I) {t:ℝ} (ht:t≤(A.disk i).radius) {k:I} (ne:k≠i):Disjoint (A.circle k) (A.collarShell i t):=by
  apply Set.disjoint_left.mpr
  rintro _ ⟨z,hz,rfl⟩ ⟨w,hw,e⟩
  exact Set.disjoint_left.mp (A.apart k i ne) ⟨z,closedBall_subset_closedBall (A.margin k).le (sphere_subset_closedBall hz),rfl⟩
    ⟨w,(by rw [mem_closedBall,dist_zero_right];exact hw.2.trans ht),e⟩

theorem old_circle_avoids_trim (i:I) {t:ℝ} (hr:A.cut i<t) (ht:t<(A.disk i).radius):
    Disjoint (A.circle i) (A.trimHole i hr ht).core:=by
  apply Set.disjoint_left.mpr
  rintro _ ⟨z,hz,rfl⟩ h
  apply h;refine mem_iUnion.mpr ⟨i,z,?_,rfl⟩
  rw [mem_ball,dist_zero_right,A.trim_cut i hr ht]
  rw [mem_sphere,dist_zero_right] at hz
  exact hz ▸ hr

end TwoAxisHelicoid.Paper.SpinHoledSphere
#print axioms TwoAxisHelicoid.Paper.SpinHoledSphere.trim_union
#print axioms TwoAxisHelicoid.Paper.SpinHoledSphere.trim_inter
#print axioms TwoAxisHelicoid.Paper.SpinHoledSphere.old_circle_avoids_trim
