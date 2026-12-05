import TwoAxisHelicoid.PaperEntireClosedComplexStripAtEveryActualBoundedAxialGap
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology
/-- Recenter and, at the upper physical face, reverse the complex
height. Both boundaries then have strictly positive inward real coordinate,
and compact interior substrips remain compact interior height ranges. -/
theorem centered_inward_complex_height_at_any_finite_face_value
    {H:ℂ→ℂ}{lo hi:ℝ}(an:AnalyticOnNhd ℂ H complexUnitDisk)
    (range:∀z∈complexUnitDisk,(H z).re∈Ioo lo hi)(cl:closure (H '' complexUnitDisk)=Complex.re ⁻¹' Icc lo hi)
    (c v:ℝ)(face:c=lo ∨ c=hi):
    ∃J:ℂ→ℂ,AnalyticOnNhd ℂ J complexUnitDisk ∧ (0:ℂ)∈closure (J '' complexUnitDisk) ∧
      (∀z∈complexUnitDisk,0<(J z).re ∧ (J z).re=|(H z).re-c| ∧ |(J z).im|=|(H z).im-v|) ∧
      ∀a b:ℝ,0<a→b<hi-lo→∃l k:ℝ,lo<l ∧ k<hi ∧ ∀z∈complexUnitDisk,(J z).re∈Icc a b→(H z).re∈Icc l k:=by
  have zero:(0:ℂ)∈complexUnitDisk:=by simp
  have order:lo<hi:=(range 0 zero).1.trans (range 0 zero).2
  let w:ℂ:=⟨c,v⟩
  have cw:w∈closure (H '' complexUnitDisk):=by
    rw [cl];change c∈Icc lo hi
    rcases face with rfl|rfl;exact ⟨le_rfl,order.le⟩;exact ⟨order.le,le_rfl⟩
  have hit(Q:ℂ→ℂ)(qc:Continuous Q)(at0:Q w=0):(0:ℂ)∈closure ((Q ∘ H) '' complexUnitDisk):=by
    rw [←at0]
    simpa only [image_image,Function.comp_def] using mem_closure_image qc.continuousAt cw
  rcases face with eq|eq
  · subst c
    let Q:=fun x:ℂ=>x-w
    refine ⟨Q ∘ H,fun z hz=>(an z hz).sub analyticAt_const,hit Q (continuous_id.sub continuous_const) (sub_self _),?_,?_⟩
    · intro z hz
      have pp:=sub_pos.mpr (range z hz).1
      change 0<(H z).re-lo ∧ (H z).re-lo=|(H z).re-lo| ∧ |(H z).im-v|=|(H z).im-v|
      exact ⟨pp,(abs_of_pos pp).symm,rfl⟩
    · intro a b ap bp
      refine ⟨lo+a,lo+b,by linarith,by linarith,fun z _ sub=>?_⟩
      change a≤(H z).re-lo ∧ (H z).re-lo≤b at sub
      constructor <;> linarith [sub.1,sub.2]
  · subst c
    let Q:=fun x:ℂ=>w-x
    refine ⟨Q ∘ H,fun z hz=>analyticAt_const.sub (an z hz),hit Q (continuous_const.sub continuous_id) (sub_self _),?_,?_⟩
    · intro z hz
      have neg:=sub_neg.mpr (range z hz).2
      change 0<hi-(H z).re ∧ hi-(H z).re=|(H z).re-hi| ∧ |v-(H z).im|=|(H z).im-v|
      exact ⟨by linarith,by rw [abs_of_neg neg,neg_sub],abs_sub_comm _ _⟩
    · intro a b ap bp
      refine ⟨hi-b,hi-a,by linarith,by linarith,fun z _ sub=>?_⟩
      change a≤hi-(H z).re ∧ hi-(H z).re≤b at sub
      constructor <;> linarith [sub.1,sub.2]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.centered_inward_complex_height_at_any_finite_face_value
