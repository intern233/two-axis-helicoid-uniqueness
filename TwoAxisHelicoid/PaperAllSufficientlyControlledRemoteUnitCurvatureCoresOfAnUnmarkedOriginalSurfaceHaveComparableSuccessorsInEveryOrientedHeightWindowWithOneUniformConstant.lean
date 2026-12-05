import TwoAxisHelicoid.PaperEveryPrescribedNormalizedCurvatureCoreSequenceWithExpandingControlOutsideTheOriginalGenusCoreHasAProperlyEmbeddedNonflatPointedPlane
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff
/-- At a fixed prescribed normalized height and tolerance, one finite constant works
for all sufficiently far original curvature cores with a sufficiently large controlled
window, not only cores chosen from one subsequence. In every direction a comparable
curvature point lies in the required height window. -/
theorem uniformly_comparable_original_curvature_cores_in_each_prescribed_oriented_height_window_of_every_sufficiently_controlled_remote_blowup_pair
    (s:PaperSurface)(H:ℝ){ε:ℝ}(ep:0<ε):
    ∃K:ℕ,∀b>0,∀p:s.carrier,
      let X:=coordinateToEuclidean ∘ s.position
      let Y:=centeredCurvatureDilation s.position p b
      let Z:=coordinateToEuclidean ∘ Y
      (K:ℝ)<‖X p‖ → (K:ℝ)<b*‖X p‖ → surfaceCurvatureScale Y p=1 →
      (∀t:s.carrier,‖Z t‖<(K:ℝ)→surfaceCurvatureScale Y t≤2) →
      ∀n:E3,‖n‖=1→∃w:s.carrier,‖Z w‖<(K:ℝ) ∧
        1<((K:ℝ)+1)*surfaceCurvatureScale (fun t=>b • s.position t) w ∧ |inner ℝ (Z w) n-H|<ε:=by
  classical
  let X:=coordinateToEuclidean ∘ s.position
  let Y:=fun p b=>centeredCurvatureDilation s.position p b
  let Z:=fun p b=>coordinateToEuclidean ∘ Y p b
  let P:=fun (k:ℕ) b p=>∀n:E3,‖n‖=1→∃w:s.carrier,‖Z p b w‖<(k:ℝ) ∧
    1<((k:ℝ)+1)*surfaceCurvatureScale (fun t=>b • s.position t) w ∧ |inner ℝ (Z p b w) n-H|<ε
  change ∃k:ℕ,∀b>0,∀p:s.carrier,(k:ℝ)<‖X p‖→(k:ℝ)<b*‖X p‖→surfaceCurvatureScale (Y p b) p=1→
    (∀t:s.carrier,‖Z p b t‖<(k:ℝ)→surfaceCurvatureScale (Y p b) t≤2)→P k b p
  by_contra! bad
  choose b bp q farRaw farNorm unit cur fail using bad
  have room(B J:ℝ):∀ᶠ i in atTop,b i*B+J<b i*‖X (q i)‖:=by
    filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (2*B),
      (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (2*J)] with i ib ij
    have x:2*B<‖X (q i)‖:=ib.trans_lt (farRaw i)
    have y:2*J<b i*‖X (q i)‖:=ij.trans_lt (farNorm i)
    nlinarith only [y,mul_lt_mul_of_pos_left x (bp i)]
  have bound(R:ℝ)(_rp:0<R):∀ᶠ i in atTop,∀w:s.carrier,‖Z (q i) (b i) w‖<R→surfaceCurvatureScale (Y (q i) (b i)) w≤2:=by
    filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop R] with i large w h
    exact cur i w (h.trans_le large)
  let l:=Ultrafilter.of (atTop:Filter ℕ)
  have finer:(l:Filter ℕ)≤atTop:=Ultrafilter.of_le _
  obtain ⟨F,⟨A⟩,pr,_,_,base,_,side⟩:=all_prescribed_pointed_unit_curvature_sequences_with_expanding_physical_control_far_from_the_genus_core_have_a_properly_embedded_entire_nonflat_limit s q b bp room unit bound l finer
  obtain ⟨K,late⟩:=A.comparable_original_curvature_points_in_every_oriented_slab bp pr base side H ep
  obtain ⟨i,good,large⟩:=(late.and ((eventually_ge_atTop K).filter_mono finer)).exists
  apply fail i
  intro n un
  obtain ⟨w,short,hit,inSlab⟩:=good n un
  have big:(K:ℝ)≤(i:ℝ):=by exact_mod_cast large
  exact ⟨w,short.trans_le big,hit.trans_le (mul_le_mul_of_nonneg_right (add_le_add_left big 1) (surfaceCurvatureScale_nonnegative _ _)),inSlab⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.uniformly_comparable_original_curvature_cores_in_each_prescribed_oriented_height_window_of_every_sufficiently_controlled_remote_blowup_pair
