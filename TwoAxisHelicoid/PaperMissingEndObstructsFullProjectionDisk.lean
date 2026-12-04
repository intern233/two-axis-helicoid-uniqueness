import TwoAxisHelicoid.PaperDiskRadialLimitExtension
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped NNReal

/-- If a full inverse disk existed around a late term of a missing Cauchy
sequence, the inverse would agree on the connected intrinsic ball with the
actual lift and would attain the missing endpoint. The projection need only
be locally invertible inside the given tube. -/
theorem missing_cauchy_tail_obstructs_full_inverse_disk
    {M : Type*} [MetricSpace M] (F : M → ℂ) {K : ℝ≥0} (lip : LipschitzWith K F)
    (connectedBalls : ∀ p : M, ∀ r : ℝ, 0 < r → IsPreconnected (ball p r))
    {u : ℕ → M} (cu : CauchySeq u) (missing : ¬ ∃ x, Tendsto u atTop (𝓝 x))
    {d R : ℝ} (dp : 0 < d) (Rp : 0 < R)
    (localF : ∀ᶠ j in atTop, IsLocalHomeomorphOn F (ball (u j) d)) :
    ∀ᶠ j in atTop,
      ¬ Nonempty (PointedProjectionDisk (fun x : ball (u j) d => F x)
        (⟨u j,mem_ball_self dp⟩ : ball (u j) d) R) := by
  let e := min (d/2) (R/(2*((K:ℝ)+1)))
  have ep : 0 < e := lt_min (by positivity) (by positivity)
  have ed : e < d := (min_le_left _ _).trans_lt (by linarith)
  have kR : (K:ℝ)*e < R := by
    have em : e ≤ R / (2*((K:ℝ)+1)) := min_le_right _ _
    have pos : 0 < 2*((K:ℝ)+1) := by positivity
    have h := (le_div_iff₀ pos).mp em
    nlinarith [mul_nonneg K.2 ep.le]
  obtain ⟨N,near⟩ := Metric.cauchySeq_iff.mp cu e ep
  obtain ⟨z,limit⟩ := cauchySeq_tendsto_of_complete (lip.uniformContinuous.comp_cauchySeq cu)
  filter_upwards [eventually_ge_atTop N,localF] with j hj loc
  rintro ⟨L⟩
  let U := ball (u j) d
  let V := ball (u j) e
  let F' := U.domRestrict F
  have iU : IsLocalHomeomorph F' := by
    apply isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mpr
    exact loc.comp isOpen_ball.isOpenEmbedding_subtypeVal.isLocalHomeomorph.isLocalHomeomorphOn
      (fun x _ => x.2)
  have sub : V ⊆ U := ball_subset_ball ed.le
  have image (x : V) : F x ∈ ball (F (u j)) R :=
    (lip.dist_le_mul x (u j)).trans_lt ((mul_le_mul_of_nonneg_left x.2.le K.2).trans_lt kR)
  let h₁ : V → U := inclusion sub
  let h₂ (x : V) : U := L.lift (F x)
  have hV : PreconnectedSpace V := isPreconnected_iff_preconnectedSpace.mp (connectedBalls _ _ ep)
  let _ := hV
  have agree : h₁ = h₂ := by
    apply (T2Space.isSeparatedMap F').eq_of_comp_eq iU.isLocallyInjective
      (continuous_inclusion sub) (a := (⟨u j,mem_ball_self ep⟩ : V))
    · exact L.continuousOn.comp_continuous (f := fun y : V => F y.val)
        (lip.continuous.comp continuous_subtype_val) image
    · exact funext (fun x => (L.right_inv _ (image x)).symm)
    · exact L.center.symm
  have incl : z ∈ closedBall (F (u j)) ((K:ℝ)*e) := by
    apply isClosed_closedBall.mem_of_tendsto limit
    filter_upwards [eventually_ge_atTop N] with i hi
    exact (lip.dist_le_mul (u i) (u j)).trans (mul_le_mul_of_nonneg_left (near i hi j hj).le K.2)
  have zin : z ∈ ball (F (u j)) R := (show dist z (F (u j)) ≤ (K:ℝ)*e from incl).trans_lt kR
  have cv := (continuous_subtype_val.tendsto (L.lift z)).comp
    ((L.continuousOn.continuousAt (isOpen_ball.mem_nhds zin)).tendsto.comp limit)
  apply missing ⟨(L.lift z).val,cv.congr' ?_⟩
  filter_upwards [eventually_ge_atTop N] with i hi
  exact (congrArg Subtype.val (congrFun agree (⟨u i,near i hi j hj⟩ : V))).symm

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.missing_cauchy_tail_obstructs_full_inverse_disk
