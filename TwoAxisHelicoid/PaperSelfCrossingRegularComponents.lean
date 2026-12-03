import TwoAxisHelicoid.PaperCrossingJoinedRegularCircle
import TwoAxisHelicoid.PaperPeriodicCurveHomologyCuts

/-! Resolving one transverse self-crossing: closed smooth curves and the four-arc
surgery identity in singular homology. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Metric Bundle CategoryTheory
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 1600000

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

def selfCrossingExteriorDuration (δ L : ℝ) := L/δ-4
def selfCrossingCurveDuration (δ L : ℝ) := selfCrossingExteriorDuration δ L+3

def selfCrossingComponentTimeline (g k : ℝ → Y) (δ L t : ℝ) : Y :=
  let A := selfCrossingExteriorDuration δ L
  if t≤A then g (δ*(t+2)) else if t≤A+3 then k (t-A-1) else g (δ*(t-A-1))

/-- A resolved branch which joins an outgoing point to an incoming point on the
same original circle closes along the exterior arc, retaining its original parametrization. -/
theorem selfCrossingComponent_closes {f g k : ℝ → Y} (δ L : ℝ) (pos : 0<δ) (small : 8*δ<L)
    (shift : ∀ t,g (t+L)=f t) (rg : ∀ t,SmoothRegularSurfaceGerm g t)
    (rk : ∀ t∈Icc (-1:ℝ) 2,SmoothRegularSurfaceGerm k t)
    (left : ∀ t∈Icc (-1:ℝ) 0,k t=f (δ*(t-1)))
    (right : ∀ t∈Icc (1:ℝ) 2,k t=g (δ*t)) :
    ∃ w : RegularSpinCurve Y,ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (circleRealParameter w.map) ∧
      (∀ t∈Icc (0:ℝ) 1,w.map (t : OrientationCircle)=
        selfCrossingComponentTimeline g k δ L (selfCrossingCurveDuration δ L*t)) := by
  let A := selfCrossingExteriorDuration δ L
  let T := selfCrossingCurveDuration δ L
  let w := selfCrossingComponentTimeline g k δ L
  have len : δ*(A+4)=L := by unfold A selfCrossingExteriorDuration; field_simp [pos.ne']; ring
  have apos : 4<A := by
    by_contra! h
    nlinarith [mul_nonneg pos.le (sub_nonneg.mpr h)]
  have teq : T=A+3 := rfl
  have tp : 0<T := by rw [teq];linarith
  have wf (t : ℝ) : w t=(if t≤A then g (δ*(t+2)) else if t≤A+3 then k (t-A-1) else g (δ*(t-A-1))) := rfl
  have h₁ (t : ℝ) (h : t<A+1) : w t=g (δ*(t+2)) := by
    rw [wf]
    by_cases r : t≤A
    · rw [ite_eq_left r]
    rw [ite_eq_right r,ite_eq_left (by linarith : t≤A+3),left _ ⟨by linarith,by linarith⟩]
    rw [←shift]
    congr 1
    linear_combination -len
  have h₂ (t : ℝ) (h : t∈Ioo A (A+3)) : w t=k (t-A-1) := by
    rw [wf,ite_eq_right (not_le.mpr h.1),ite_eq_left h.2.le]
  have h₃ (t : ℝ) (h : A+2<t) : w t=g (δ*(t-A-1)) := by
    rw [wf,ite_eq_right (by linarith : ¬t≤A)]
    split_ifs with r
    · exact right _ ⟨by linarith,by linarith⟩
    · rfl
  have reg (t : ℝ) : SmoothRegularSurfaceGerm w t := by
    by_cases a : t<A+1
    · have h := ((hasDerivAt_id t).add_const 2).const_mul δ
      simp only [id_eq] at h
      exact (SmoothRegularSurfaceGerm.reparam (g:=fun s : ℝ=>δ*(s+2)) (rg _) (by fun_prop)
        (by rw [h.deriv,mul_one];exact pos.ne')).congr ((gt_mem_nhds a).mono h₁)
    by_cases b : t<A+3
    · have m : t∈Ioo A (A+3) := ⟨by linarith,b⟩
      have h := ((hasDerivAt_id t).sub_const A).sub_const 1
      simp only [id_eq] at h
      exact (SmoothRegularSurfaceGerm.reparam (g:=fun s : ℝ=>s-A-1) (rk _ ⟨by linarith,by linarith⟩)
        (by fun_prop) (by rw [h.deriv];norm_num)).congr (by
          filter_upwards [isOpen_Ioo.mem_nhds m] with s hs using h₂ _ hs)
    · have m : A+2<t := by linarith
      have h := (((hasDerivAt_id t).sub_const A).sub_const 1).const_mul δ
      simp only [id_eq] at h
      exact (SmoothRegularSurfaceGerm.reparam (g:=fun s : ℝ=>δ*(s-A-1)) (rg _) (by fun_prop)
        (by rw [h.deriv,mul_one];exact pos.ne')).congr ((lt_mem_nhds m).mono h₃)
  let G := fun t : ℝ=>w (T*t)
  have rG (t : ℝ) : SmoothRegularSurfaceGerm G t := by
    have d := (hasDerivAt_id t).const_mul T
    simp only [id_eq] at d
    exact SmoothRegularSurfaceGerm.reparam (g:=fun s : ℝ=>T*s) (reg _) (by fun_prop)
      (by rw [d.deriv,mul_one];exact tp.ne')
  have seam : (fun s : ℝ=>G (s+1))=ᶠ[𝓝 0] G := by
    have i : ∀ᶠ s : ℝ in 𝓝 0,T*s<A+1 :=
      (show ContinuousAt (fun s : ℝ=>T*s) 0 by fun_prop) (gt_mem_nhds (show T*0<A+1 by linarith))
    have j : ∀ᶠ s : ℝ in 𝓝 0,A+2<T*(s+1) :=
      (show ContinuousAt (fun s : ℝ=>T*(s+1)) 0 by fun_prop) (lt_mem_nhds (show A+2<T*(0+1) by rw [teq];linarith))
    filter_upwards [i,j] with t p q
    change w (T*(t+1))=w (T*t)
    rw [h₃ _ q,h₁ _ p,teq]
    congr 1
    ring
  obtain ⟨v,sv,eq,_⟩ := regular_surface_curve_of_closed_collar G (fun t _=>rG t) seam
  exact ⟨v,sv,eq⟩

theorem selfCrossingComponentTimeline_pieces {f g k : ℝ → Y} {δ L : ℝ}
    (pos : 0<δ) (_small : 8*δ<L) (shift : ∀ t,g (t+L)=f t)
    (left : ∀ t∈Icc (-1:ℝ) 0,k t=f (δ*(t-1))) :
    let A := selfCrossingExteriorDuration δ L
    let T := selfCrossingCurveDuration δ L
    (∀ t∈Icc (0:ℝ) A,selfCrossingComponentTimeline g k δ L t=g (δ*(t+2))) ∧
    (∀ t∈Icc A T,selfCrossingComponentTimeline g k δ L t=k (t-A-1)) := by
  intro A T
  have len : δ*(A+4)=L := by unfold A selfCrossingExteriorDuration;field_simp [pos.ne']; ring
  constructor
  · intro t ht
    exact ite_eq_left ht.2
  · intro t ht
    unfold selfCrossingComponentTimeline
    change (if t≤A then _ else if t≤A+3 then _ else _)=_
    by_cases h : t≤A
    · have eq : t=A := le_antisymm h ht.1
      subst t
      rw [ite_eq_left (le_refl A),sub_self,zero_sub,left _ ⟨by norm_num,by norm_num⟩,←shift]
      congr 1
      linear_combination len
    · rw [ite_eq_right h,ite_eq_left (show t≤A+3 from ht.2)]

/-- The two actual component circles obtained from a transverse double point of one
closed regular curve exist simultaneously, in every chosen neighborhood. -/
theorem surface_actual_self_crossing_splits (u : RegularSpinCurve Y)
    (hu : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (circleRealParameter u.map))
    (s : ℝ) (hs : s∈Ioo (0:ℝ) 1) (cross : circleRealParameter u.map 0=circleRealParameter u.map s)
    {W : Set Y} (op : IsOpen W) (cw : circleRealParameter u.map 0∈W) (bound : ℝ) (hp : 0<bound) :
    let f := circleRealParameter u.map
    let g := fun t : ℝ=>f (t+s)
    let e := chartAt ℂ (f 0)
    crossingDeterminant (deriv (e ∘ f) 0) (deriv (e ∘ g) 0)≠0 →
    ∃ (R : SurfaceCrossingResolution f g W) (w₁ w₂ : RegularSpinCurve Y),
      R.scale<bound ∧ 8*R.scale<1-s ∧ 8*R.scale<s ∧
      ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (circleRealParameter w₁.map) ∧
      ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (circleRealParameter w₂.map) ∧
      (∀ t∈Icc (0:ℝ) 1,w₁.map (t : OrientationCircle)=
        selfCrossingComponentTimeline g R.first R.scale (1-s) (selfCrossingCurveDuration R.scale (1-s)*t)) ∧
      (∀ t∈Icc (0:ℝ) 1,w₂.map (t : OrientationCircle)=
        selfCrossingComponentTimeline f R.second R.scale s (selfCrossingCurveDuration R.scale s*t)) := by
  intro f g e tr
  have sg : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ g :=
    hu.comp ((contDiff_id.add contDiff_const : ContDiff ℝ ∞ (fun t : ℝ=>t+s)).contMDiff)
  have cr : f 0=g 0 := by simpa only [g,zero_add] using cross
  obtain ⟨R,ss⟩ := surface_transverse_curves_have_local_resolution hu sg cr op cw tr
    (min ((min (1-s) s)/8) bound) (lt_min (div_pos (lt_min (by linarith [hs.2]) hs.1) (by norm_num)) hp)
  have sm := ss.trans_le (min_le_left _ _)
  have sb := ss.trans_le (min_le_right _ _)
  have a := min_le_left (1-s) s
  have b := min_le_right (1-s) s
  have sm₁ : 8*R.scale<1-s := by linarith
  have sm₂ : 8*R.scale<s := by linarith
  have rf (t : ℝ) : SmoothRegularSurfaceGerm f t := ⟨hu t,u.regular t⟩
  have rg (t : ℝ) : SmoothRegularSurfaceGerm g t := by
    have d := (hasDerivAt_id t).add_const s
    simp only [id_eq] at d
    exact SmoothRegularSurfaceGerm.reparam (g:=fun t : ℝ=>t+s) (rf _) (by fun_prop)
      (by rw [d.deriv];norm_num)
  have r₁ (t : ℝ) (ht : t∈Icc (-1:ℝ) 2) : SmoothRegularSurfaceGerm R.first t :=
    SmoothRegularSurfaceGerm.of_fixed_chart (f 0) (R.first_chart t ht) (R.first_smooth t ht)
      (fun h=>crossingTangentCone_missing_zero _ _ (h ▸ R.first_velocity t ht))
  have r₂ (t : ℝ) (ht : t∈Icc (-1:ℝ) 2) : SmoothRegularSurfaceGerm R.second t :=
    SmoothRegularSurfaceGerm.of_fixed_chart (f 0) (R.second_chart t ht) (R.second_smooth t ht)
      (fun h=>crossingTangentCone_missing_zero _ _ (h ▸ R.second_velocity t ht))
  have shift₁ (t : ℝ) : g (t+(1-s))=f t := by
    change f ((t+(1-s))+s)=f t
    rw [show (t+(1-s))+s=t+1 by ring]
    exact circleRealParameter_periodic u.map t
  obtain ⟨w₁,sw₁,i₁⟩ := selfCrossingComponent_closes _ _ R.scale_pos sm₁ shift₁ rg r₁ R.first_left R.first_right
  obtain ⟨w₂,sw₂,i₂⟩ := selfCrossingComponent_closes _ _ R.scale_pos sm₂ (fun t=>rfl : ∀ t,f (t+s)=g t) rf r₂ R.second_left R.second_right
  exact ⟨R,w₁,w₂,sb,sm₁,sm₂,sw₁,sw₂,i₁,i₂⟩

/-- Splitting a one-component loop into two along four arcs preserves the sum of
ordinary edge classes when all rewired arcs lie in one simply connected set. -/
theorem affineCurveEdge_oriented_split {X : Type} [TopologicalSpace X] (u w₁ w₂ : C(ℝ,X))
    (up : Function.Periodic u 1) (p₁ : Function.Periodic w₁ 1) (p₂ : Function.Periodic w₂ 1)
    (a b c d x₁ x₂ : ℝ) {S : Set X} (simple : IsSimplyConnected S)
    (out₁ : ∀ t,affineCurveSegment w₁ 0 x₁ t=affineCurveSegment u d (a+1) t)
    (out₂ : ∀ t,affineCurveSegment w₂ 0 x₂ t=affineCurveSegment u b c t)
    (old₁ : range (affineCurveSegment u a b)⊆S) (old₂ : range (affineCurveSegment u c d)⊆S)
    (new₁ : range (affineCurveSegment w₁ x₁ 1)⊆S) (new₂ : range (affineCurveSegment w₂ x₂ 1)⊆S) :
    affineCurveEdge w₁ 0 1+affineCurveEdge w₂ 0 1=affineCurveEdge u 0 1 := by
  have tips {f g : C(ℝ,X)} {a b c d : ℝ} (h : ∀ t,affineCurveSegment f a b t=affineCurveSegment g c d t) :
      f a=g c ∧ f b=g d :=
    ⟨(affineCurveSegment f a b).source.symm.trans ((h 0).trans (affineCurveSegment g c d).source),
     (affineCurveSegment f a b).target.symm.trans ((h 1).trans (affineCurveSegment g c d).target)⟩
  obtain ⟨d₀,d₁⟩ := tips out₁
  obtain ⟨b₀,c₁⟩ := tips out₂
  have t₁ : w₁ 1=u d := (by simpa only [zero_add] using p₁ 0 : w₁ 1=w₁ 0).trans d₀
  have t₂ : w₂ 1=u b := (by simpa only [zero_add] using p₂ 0 : w₂ 1=w₂ 0).trans b₀
  let h₁ := (affineCurveSegment w₁ x₁ 1).cast (d₁.trans (up a)).symm t₁.symm
  let h₂ := (affineCurveSegment w₂ x₂ 1).cast c₁.symm t₂.symm
  have rel := generalPathEdgeClass_patch_four (affineCurveSegment u a b) (affineCurveSegment u c d)
    h₁ h₂ simple old₁ old₂ new₁ new₂
  have q₁ : generalPathEdgeClass h₁=affineCurveEdge w₁ x₁ 1 := generalPathEdgeClass_congr_points (fun _=>rfl)
  have q₂ : generalPathEdgeClass h₂=affineCurveEdge w₂ x₂ 1 := generalPathEdgeClass_congr_points (fun _=>rfl)
  rw [q₁,q₂] at rel
  change affineCurveEdge w₁ x₁ 1+affineCurveEdge w₂ x₂ 1=affineCurveEdge u a b+affineCurveEdge u c d at rel
  have o₁ : affineCurveEdge w₁ 0 x₁=affineCurveEdge u d (a+1) := generalPathEdgeClass_congr_points out₁
  have o₂ : affineCurveEdge w₂ 0 x₂=affineCurveEdge u b c := generalPathEdgeClass_congr_points out₂
  rw [affineCurveEdge_join w₁ 0 x₁ 1,affineCurveEdge_join w₂ 0 x₂ 1,o₁,o₂,
    affineCurveEdge_periodic_cut u up a b,affineCurveEdge_join u b c (a+1),affineCurveEdge_join u c d (a+1)]
  calc
    _ = (affineCurveEdge w₁ x₁ 1+affineCurveEdge w₂ x₂ 1)+(affineCurveEdge u b c+affineCurveEdge u d (a+1)) := by abel
    _ = _ := by rw [rel]; abel

end TwoAxisHelicoid.Paper
