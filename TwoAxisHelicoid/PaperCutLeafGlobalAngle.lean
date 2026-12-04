import TwoAxisHelicoid.PaperStraightenedLeafWinding

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Topology Complex
open scoped Topology RealInnerProductSpace

private theorem halfplane_angular_coordinate {U : Set ℂ}
    (op:IsOpen U) (cv:Convex ℝ U) (ne:U.Nonempty)
    (g:ℂ→OrientationCircle) (cg:ContinuousOn g U) :
    ∃ f:ℂ→ℝ,ContinuousOn f U ∧ ∀ z∈U,(f z:OrientationCircle)=g z := by
  classical
  let : ContractibleSpace U := cv.contractibleSpace ne
  let : LocallyPathConnectedSpace U := op.locallyPathConnectedSpace
  let G : C(U,OrientationCircle) := ⟨fun z => g z,cg.domRestrict⟩
  let v : U := ⟨ne.choose,ne.choose_spec⟩
  obtain ⟨b,hb⟩ := (Quotient.mk_surjective : Surjective ((↑) : ℝ → OrientationCircle)) (G v)
  obtain ⟨F,⟨_,lift⟩,_⟩ := (AddCircle.isCoveringMap_coe (1:ℝ)).existsUnique_continuousMap_lifts G v b hb
  let f(z:ℂ):ℝ := if hz:z∈U then F ⟨z,hz⟩ else 0
  have fixed (z:U):f z=F z:=by simp [f,z.property]
  refine ⟨f,continuousOn_iff_continuous_domRestrict.mpr ?_,?_⟩
  · exact F.continuous.congr (fun z=>(fixed z).symm)
  · intro z hz
    rw [fixed ⟨z,hz⟩]
    exact congrFun lift ⟨z,hz⟩

/-- A single-valued real polar angle exists on the entire embedded leaf
with its straight line removed. The two components may choose independent
additive constants. -/
theorem cut_straightened_leaf_has_global_angle (X:ℂ→E3) (emb:Topology.IsEmbedding X)
    (m:E3) (axis:∀z:ℂ,X z∈range (fun t:ℝ=>t • m) ↔ z.im=0)
    (P:E3→ℂ) (cp:Continuous P) (ker:∀v,P v=0 ↔ v∈range (fun t:ℝ=>t • m)) :
    ∃ f:C({v:E3 | v∈range X ∧ P v≠0},ℝ),∀v,(f v:OrientationCircle)=planeOrientationDirection (P v) := by
  let g:=fun z:ℂ=>planeOrientationDirection (P (X z))
  have c (z:ℂ) (n:z.im≠0) : ContinuousAt g z :=
    ((planeOrientationDirection_continuousAt (z:=P (X z))
      (fun e=>n ((axis z).1 ((ker (X z)).1 e)))).comp cp.continuousAt).comp emb.continuous.continuousAt
  have pos:=isOpen_lt (continuous_const (y:=(0:ℝ))) continuous_im
  have neg:=isOpen_lt continuous_im (continuous_const (y:=(0:ℝ)))
  obtain ⟨u,cu,up⟩ := halfplane_angular_coordinate pos (convex_halfSpace_im_gt 0) ⟨I,by simp⟩ g
    (fun z hz=>(c z (ne_of_gt hz)).continuousWithinAt)
  obtain ⟨d,cd,down⟩ := halfplane_angular_coordinate neg (convex_halfSpace_im_lt 0) ⟨-I,by simp⟩ g
    (fun z hz=>(c z (ne_of_lt hz)).continuousWithinAt)
  let b(z:ℂ):=if 0<z.im then u z else d z
  have cb (z:ℂ) (n:z.im≠0):ContinuousAt b z:=by
    rcases lt_or_gt_of_ne n with h|h
    · apply (cd.continuousAt (neg.mem_nhds h)).congr_of_eventuallyEq
      filter_upwards [neg.mem_nhds h] with y hy
      simp [b,not_lt_of_gt hy]
    · apply (cu.continuousAt (pos.mem_nhds h)).congr_of_eventuallyEq
      filter_upwards [pos.mem_nhds h] with y hy
      simp [b,hy]
  let D:={v:E3 | v∈range X ∧ P v≠0}
  choose w eq using (fun v:D => v.2.1)
  have right:X ∘ w=(Subtype.val : D→E3):=funext eq
  have cw : Continuous w:= emb.continuous_iff.mpr (right ▸ continuous_subtype_val)
  have nz(v:D):(w v).im≠0:= fun h=>v.2.2 ((eq v) ▸ (ker _).2 ((axis _).2 h))
  refine ⟨⟨b ∘ w,continuous_iff_continuousAt.mpr fun v=>(cb _ (nz v)).comp cw.continuousAt⟩,?_⟩
  intro v
  change (b (w v):OrientationCircle) = _
  rw [←eq v]
  rcases lt_or_gt_of_ne (nz v) with h|h
  · simpa [b,not_lt_of_gt h,g] using down (w v) h
  · simpa [b,h,g] using up (w v) h
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.cut_straightened_leaf_has_global_angle
