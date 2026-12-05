import TwoAxisHelicoid.PaperNoMaterialContinuumCanSurroundTheCenterOfAnExteriorClosableEscapingCrosscutWhileAvoidingThatCrosscutAndItsConnectedExterior
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology

/-- A disk and a long transversal on the same original material sheet. Opposite
caps cannot attach both halves of its disk to a single connected core while the
transversal closes outside all four pieces. -/
theorem two_caps_off_a_material_disk_cannot_both_join_the_same_core_across_an_exterior_closable_perpendicular_diameter_of_arbitrary_length
    (s:PaperSurface)(base:s.carrier):∃K:Set s.carrier,IsCompact K ∧
    ∀{H:ℝ},1<H→∀{c:ℝ},0<c→c≤1→∀F:ℂ→s.carrier,
    let W:=closedBall (0:ℂ) c
    let v:=fun t:ℝ=>((H*t:ℝ):ℂ)*Complex.I
    let V:=v '' Icc (-1:ℝ) 1
    let u:=F ∘ v
    ContinuousOn F (W∪V)→InjOn F (W∪V)→F '' W∈𝓝 (F 0)→
    Disjoint (F '' V) K→∀G:Set s.carrier,IsOpen G→IsPreconnected G→Disjoint G K→
    u (-1)∈G→u 1∈G→Disjoint (F '' W) G→
    ∀B L R:Set s.carrier,IsPreconnected B→IsPreconnected L→IsPreconnected R→
      (B∩L).Nonempty→(B∩R).Nonempty→F (-(c:ℂ))∈L→F (c:ℂ)∈R→
      Disjoint (B∪L∪R) (F '' V∪G)→False := by
  obtain ⟨K,kc,obstruct⟩:=an_actual_material_crosscut_escaping_the_topological_core_and_closable_in_a_connected_exterior_excludes_any_global_detour_covering_both_of_its_local_sides s base
  refine ⟨K,kc,?_⟩
  intro H hH c cp c1 F W v V u fc inj inn tail G go gc gk left right web B L R pb pl pr bl br lc rc avoid
  let I:=Icc (-1:ℝ) 1
  have vc:Continuous v:=(Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const
  have vi:Injective v:=by
    intro t q eq
    have im:H*t=H*q:=by simpa only [v,Complex.mul_I_im,Complex.ofReal_re] using congrArg Complex.im eq
    exact mul_left_cancel₀ (by linarith : H≠0) im
  have incl:MapsTo v I (W∪V):=fun t ht=>Or.inr (mem_image_of_mem _ ht)
  have u0:u 0=F 0:=by simp [u,v]
  have img:u '' I=F '' V:=by rw [←image_comp]
  let A:=W∩Complex.reCLM ⁻¹' Iio 0
  let D:=W∩Complex.reCLM ⁻¹' Ioi 0
  have pa:IsPreconnected A:=((convex_closedBall (0:ℂ) c).inter ((convex_Iio (0:ℝ)).linear_preimage Complex.reCLM.toLinearMap)).isPreconnected
  have pd:IsPreconnected D:=((convex_closedBall (0:ℂ) c).inter ((convex_Ioi (0:ℝ)).linear_preimage Complex.reCLM.toLinearMap)).isPreconnected
  have closedPlus:(c:ℂ)∈W:=by apply mem_closedBall_zero_iff.mpr;simp only [Complex.norm_real,Real.norm_of_nonneg cp.le,le_refl]
  have closedMinus:-(c:ℂ)∈W:=mem_closedBall_zero_iff.mpr ((norm_neg _).le.trans (mem_closedBall_zero_iff.mp closedPlus))
  have endA:-(c:ℂ)∈A:=⟨closedMinus,by change -(c:ℂ).re<0;simpa only [Complex.ofReal_re,neg_lt_zero] using cp⟩
  have endD:(c:ℂ)∈D:=⟨closedPlus,cp⟩
  have ca:=pa.image F (fc.mono (fun x h=>Or.inl h.1))
  have cd:=pd.image F (fc.mono (fun x h=>Or.inl h.1))
  obtain ⟨a,ab,al⟩:=bl
  obtain ⟨b,bb,br'⟩:=br
  let T:=(B∪L∪R) ∪ F '' A ∪ F '' D
  have corePre:IsPreconnected (B∪L∪R):=(pb.union a ab al pl).union b (Or.inl bb) br' pr
  have lm:F (-(c:ℂ))∈B∪L∪R:=Or.inl (Or.inr lc)
  have rm:F (c:ℂ)∈(B∪L∪R)∪F '' A:=Or.inl (Or.inr rc)
  have first:IsPreconnected ((B∪L∪R)∪F '' A):=corePre.union _ lm (mem_image_of_mem F endA) ca
  have pre:IsPreconnected T:=first.union _ rm (mem_image_of_mem F endD) cd
  have dis:∀z∈W,z.re≠0→F z∉F '' V∪G:=by
    rintro z zw ne (⟨y,⟨t,ht,rfl⟩,eq⟩|outer)
    · have id:=inj (Or.inr (mem_image_of_mem _ ht)) (Or.inl zw) eq
      exact ne (by rw [←id];simp [v])
    · exact disjoint_left.mp web (mem_image_of_mem _ zw) outer
  apply obstruct u (fc.comp vc.continuousOn incl) (inj.comp vi.injOn incl) (by rw [img];exact tail) G go gc gk left right
    (by rw [u0];exact fun h=>disjoint_left.mp web (mem_image_of_mem _ (mem_closedBall_self cp.le)) h) T pre
  · apply disjoint_left.mpr
    intro y yt ybad
    rw [img] at ybad
    rcases yt with (all|⟨z,za,rfl⟩)|⟨z,zd,rfl⟩
    · exact disjoint_left.mp avoid all ybad
    · exact dis _ za.1 (ne_of_lt za.2) ybad
    · exact dis _ zd.1 (ne_of_gt zd.2) ybad
  · rw [u0,img]
    filter_upwards [inn] with p hp
    intro off
    obtain ⟨z,zw,e⟩:=hp
    subst p
    rcases lt_trichotomy z.re 0 with neg|zero|pos
    · exact Or.inl (Or.inr (mem_image_of_mem _ (show z∈A from ⟨zw,neg⟩)))
    · exfalso
      apply off
      have zi:|z.im|≤1:= (Complex.abs_im_le_norm z).trans ((mem_closedBall_zero_iff.mp zw).trans c1)
      have ht:z.im/H∈I:=⟨(le_div_iff₀ (by linarith : 0<H)).mpr (by linarith [(abs_le.mp zi).1]),(div_le_iff₀ (by linarith : 0<H)).mpr (by linarith [(abs_le.mp zi).2])⟩
      have id:v (z.im/H)=z:=by
        apply Complex.ext
        · simp [v,zero]
        · simp [v, mul_div_cancel₀ _ (by linarith : H≠0)]
      exact mem_image_of_mem _ (id ▸ mem_image_of_mem v ht)
    · exact Or.inr (mem_image_of_mem _ (show z∈D from ⟨zw,pos⟩))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.two_caps_off_a_material_disk_cannot_both_join_the_same_core_across_an_exterior_closable_perpendicular_diameter_of_arbitrary_length
