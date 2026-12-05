import TwoAxisHelicoid.PaperAUniversalFixedAngularWidthIsEnoughForTheSeparationOfTwoOrderedActualMinimalLogarithmicGraphsToGrowByAtMostTheFourthRootOfTheirRadiusRatioAlongAnyRadialSegment

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology ContDiff

/-- The width coordinate is measured in radians. -/
def originalPolarLogBox (L A:ℝ):Set ℂ:={z|z.re∈Ioo 0 L ∧ z.im∈Ioo 0 A}

theorem originalPolarLogBox_isOpen (L A:ℝ):IsOpen (originalPolarLogBox L A):=
  (isOpen_Ioo.preimage continuous_re).inter (isOpen_Ioo.preimage continuous_im)

theorem a_pure_imaginary_translation_preserves_the_actual_logarithmic_minimal_graph_equation
    (h:ℂ→ℝ)(b:ℂ)(br:b.re=0)(z:ℂ):
    SublinearSepLogMinimal (fun w=>h (w+b)) z ↔ SublinearSepLogMinimal h (z+b):=by
  have weight(w:ℂ):sublinearSepLogWeight (fun x=>h (x+b)) w=sublinearSepLogWeight h (w+b):=by
    simp only [sublinearSepLogWeight,fderiv_comp_add_right,add_re,br,add_zero]
  have fx:sublinearSepLogFluxX (fun x=>h (x+b))=fun w=>sublinearSepLogFluxX h (w+b):=by
    funext w;simp only [sublinearSepLogFluxX,fderiv_comp_add_right,weight]
  have fy:sublinearSepLogFluxY (fun x=>h (x+b))=fun w=>sublinearSepLogFluxY h (w+b):=by
    funext w;simp only [sublinearSepLogFluxY,fderiv_comp_add_right,weight]
  unfold SublinearSepLogMinimal
  rw [fx,fy,fderiv_comp_add_right,fderiv_comp_add_right]

/-- Both senses of material ordering give the same nonnegative one-turn gap.
Translation in the logarithmic angular coordinate preserves the exact
minimal equation and the true Euclidean slope bound. -/
theorem adjacent_turns_of_a_single_ordered_shallow_minimal_logarithmic_height_form_a_CM_separation_pair_with_gap_its_absolute_true_one_turn_height_increment
    (h:ℂ→ℝ)(L A:ℝ)(b:ℂ)(zero:b.re=0)(ang:0≤b.im)
    (fields:∀z∈originalPolarLogBox L (A+b.im),ContDiffAt ℝ 2 h z ∧ SublinearSepLogMinimal h z ∧
      fderiv ℝ h z 1 ^ 2 + fderiv ℝ h z I ^ 2 ≤ Real.exp (2*z.re)/4)
    (order:(∀z∈originalPolarLogBox L A,h z<h (z+b)) ∨ (∀z∈originalPolarLogBox L A,h (z+b)<h z)):
    ∃u v:ℂ→ℝ,CMLogSeparationPair u v (originalPolarLogBox L A) ∧
      ∀z∈originalPolarLogBox L A,v z-u z=|h (z+b)-h z|:=by
  let U:=originalPolarLogBox L A
  let V:=originalPolarLogBox L (A+b.im)
  let h':=fun w=>h (w+b)
  have win(z:ℂ)(hz:z∈U):z∈V ∧ z+b∈V:=by
    obtain ⟨⟨x0,x1⟩,⟨y0,y1⟩⟩:=hz
    change (z.re∈Ioo 0 L ∧ z.im∈Ioo 0 (A+b.im)) ∧ ( (z+b).re∈Ioo 0 L ∧ (z+b).im∈Ioo 0 (A+b.im))
    rw [add_re,add_im,zero,add_zero]
    exact ⟨⟨⟨x0,x1⟩,y0,by linarith⟩,⟨x0,x1⟩,by linarith,by linarith⟩
  have translated(z:ℂ)(hz:z∈U):ContDiffAt ℝ 2 h' z ∧ SublinearSepLogMinimal h' z ∧
      fderiv ℝ h' z 1 ^ 2 + fderiv ℝ h' z I ^ 2 ≤ Real.exp (2*z.re)/4:=by
    obtain ⟨sm,minimal,slope⟩:=fields (z+b) (win z hz).2
    refine ⟨sm.comp z (contDiffAt_id.add contDiffAt_const),(a_pure_imaginary_translation_preserves_the_actual_logarithmic_minimal_graph_equation h b zero z).2 minimal,?_⟩
    simpa only [h',fderiv_comp_add_right,add_re,zero,add_zero] using slope
  rcases order with h1|h2
  · refine ⟨h,h',⟨originalPolarLogBox_isOpen _ _,fun z hz=>(fields z (win z hz).1).1,fun z hz=>(translated z hz).1,fun z hz=>(fields z (win z hz).1).2.1,fun z hz=>(translated z hz).2.1,fun z hz=>(fields z (win z hz).1).2.2,fun z hz=>(translated z hz).2.2,h1⟩,?_⟩
    intro z hz;exact (abs_of_pos (sub_pos.mpr (h1 z hz))).symm
  · refine ⟨h',h,⟨originalPolarLogBox_isOpen _ _,fun z hz=>(translated z hz).1,fun z hz=>(fields z (win z hz).1).1,fun z hz=>(translated z hz).2.1,fun z hz=>(fields z (win z hz).1).2.1,fun z hz=>(translated z hz).2.2,fun z hz=>(fields z (win z hz).1).2.2,h2⟩,?_⟩
    intro z hz;rw [abs_of_neg (sub_neg.mpr (h2 z hz)),neg_sub]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.adjacent_turns_of_a_single_ordered_shallow_minimal_logarithmic_height_form_a_CM_separation_pair_with_gap_its_absolute_true_one_turn_height_increment
